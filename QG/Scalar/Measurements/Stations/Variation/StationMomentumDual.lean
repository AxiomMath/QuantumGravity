import QG.Scalar.Measurements.Stations.Variation.StationMomentumGraph
import QG.Scalar.Measurements.Stations.Variation.StationMomentumFloor
import QG.Scalar.Measurements.Stations.Variation.StationMomentumDifference
import QG.Scalar.Measurements.Stations.Variation.StationMomentumTensor

/-! Uniform dual control of the physical momentum rate. The longitudinal
correction is estimated in L², after applying the compact shift equation
on the same stationary branch. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param}

/-- Both constants precede the label, the points of the closed prior and
the compact tensor test. The difference uses the same free TT velocity. -/
theorem SeedBox.momentumDual (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hRadius : e.radius ≤ E.radius) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ w : Label,
      let P := fun θ => stationMomentumRate E (B.z θ) w
      let N := normAmp (amplitude c.hbar w)
      (∀ θ ∈ closedBall p B.r, StationMomentumDual (P θ) (C * N)) ∧
      ∀ θ ∈ closedBall p B.r, ∀ φ ∈ closedBall p B.r,
        StationMomentumDual (P θ - P φ) (D * ‖θ-φ‖ * N) := by
  let K := closedBall p B.r
  let y := fun θ => energyData c (B.z θ)
  let a := fun θ => E.w (coordinates 2 (y θ))
  let k := fun θ x => 1 + (E.lift (y θ)).1.1 x
  let π := fun θ => velocity (y θ) sc
  have hg := B.momentumGraph E hRadius
  have hk (θ : Param) (hθ : θ ∈ K) : Continuous (k θ) :=
    continuous_const.add ((hg θ hθ).2.2.2.1 1).continuous
  obtain ⟨δ,hδ,F,hF,hBase,hDiff⟩ := stationMomentum_floor
    (isCompact_closedBall p B.r) (convex_closedBall p B.r) a
    (fun θ hθ => (hg θ hθ).2.2.1) (fun θ hθ => (hg θ hθ).2.2.2.1)
    (fun θ hθ => (hg θ hθ).2.2.2.2.1) (fun θ hθ => (hg θ hθ).2.2.2.2.2)
  obtain ⟨G,hG,hπ,hπDiff⟩ := B.momentumSeed
  obtain ⟨H,hH,hLoad⟩ := stationMomentum_load c
  obtain ⟨T,hT,hTensor⟩ := stationMomentum_tensor_free c
  let R := max F G
  let L := 18 * (H * R) / δ
  have hR : 0 < R := hG.trans_le (le_max_right _ _)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨T + 9*L,by positivity,9 * (18 * (H*R + F*L) / δ),by positivity,?_⟩
  intro w P N
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  let v := fun θ => (Fields.stationarySliceChartDirection E (y θ) (energyData c w)).2
  let A := fun θ => radialLongitudinal (realizeAux (v θ)).1.2
  have hEq (θ : Param) (hθ : θ ∈ K) (i : Axis) (f : Test) (hf : HasCompactSupport ⇑f) :
      (∫ x : Space3, ∑ j, partialD f j x * (k θ x * A θ x i j)) =
        stationMomentumLoad c w (π θ) (partialD (k θ)) i f :=
    stationMomentum_constraint E hχ (hg θ hθ).1 (hg θ hθ).2.1 w i f hf
  have hA (θ : Param) (hθ : θ ∈ K) :
      ∀ i j, MemLp (fun x => A θ x i j) 2 volume ∧ lpNorm (fun x => A θ x i j) 2 volume ≤ L*N := by
    rw [show L*N = 18 * (H * R * N) / δ by unfold L; ring]
    apply stationMomentum_coercive hδ hF (by positivity) (k θ) (hk θ hθ) (hBase θ hθ).1 (v θ)
    intro i f hf
    rw [hEq θ hθ i f hf]
    exact hLoad hR.le w (π θ) (partialD (k θ)) ((hπ θ hθ).mono (le_max_right F G))
      (fun j => ((hBase θ hθ).2 j).mono (le_max_left F G)) i f hf
  have hP (θ : Param) : P θ = fun x i j =>
      velocity (energyData c w) (tt i j) x / c.kappa + A θ x i j :=
    funext fun x => Matrix.ext fun i j => stationMomentum_decomposition _ _ x i j
  constructor
  · intro θ hθ
    rw [hP,add_mul,mul_assoc 9]
    exact hTensor w (mul_nonneg hL.le hN) (A θ) (hA θ hθ)
  intro θ hθ φ hφ
  have hSub : P θ - P φ = A θ - A φ := by
    ext x i j
    change P θ x i j - P φ x i j = A θ x i j - A φ x i j
    rw [hP,hP,add_sub_add_left_eq_sub]
  have hCost : 9 * (18 * (H*R + F*L) / δ) * ‖θ-φ‖ * N =
      9 * (18 * (H * (R * ‖θ-φ‖) * N + F * ‖θ-φ‖ * (L*N)) / δ) := by ring
  rw [hSub,hCost]
  apply stationMomentum_tensor (by positivity)
  refine stationMomentum_difference hδ hF (by positivity) (by positivity) (by positivity)
    (k θ) (k φ) (hk θ hθ) (hk φ hφ) (hBase θ hθ).1 (hDiff θ hθ φ hφ).1
    (v θ) (v φ) (hA φ hφ) ?_
  intro i f hf
  rw [hEq θ hθ i f hf,hEq φ hφ i f hf,
    ← stationMomentum_load_sub c w (π θ) (π φ) (partialD (k θ)) (partialD (k φ))
      (hπ θ hθ).1.continuous (hπ φ hφ).1.continuous
      (fun j => ((hBase θ hθ).2 j).1.continuous)
      (fun j => ((hBase φ hφ).2 j).1.continuous) i f hf]
  exact hLoad (mul_nonneg hR.le (norm_nonneg (θ-φ))) w _ _
    ((hπDiff θ hθ φ hφ).mono (mul_le_mul_of_nonneg_right (le_max_right F G) (norm_nonneg _)))
    (fun j => ((hDiff θ hθ φ hφ).2 j).mono
      (mul_le_mul_of_nonneg_right (le_max_left F G) (norm_nonneg _))) i f hf

end QG.Scalar.Measurements.Stations
