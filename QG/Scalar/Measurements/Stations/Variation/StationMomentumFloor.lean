import QG.Scalar.Measurements.Stations.Variation.StationMomentumConformal
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! Uniform floors and multiplier weights for the realized conformal coefficient. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationMomentumWeight.mono {m : Function3} {S R : ℝ}
    (hm : StationMomentumWeight m S) (hle : S ≤ R) : StationMomentumWeight m R := by
  obtain ⟨hSmooth, hValue, hLp, hNorm, hGrad⟩ := hm
  exact ⟨hSmooth, fun x => (hValue x).trans hle, hLp, hNorm.trans hle,
    fun i => ⟨(hGrad i).1, (hGrad i).2.trans hle⟩⟩

private theorem positive_spatial_floor {g : Function3} (hg : Continuous g)
    (hPos : ∀ x, 0 < g x) (hEnd : Tendsto g (Bornology.cobounded Space3) (𝓝 1)) :
    ∃ e > (0 : ℝ), ∀ x, e ≤ g x := by
  have hOuter : ∀ᶠ x in Bornology.cobounded Space3, (1 / 2 : ℝ) < g x :=
    hEnd.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R, _, hR⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp hOuter
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Space3) (max R 0)).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (le_max_right R 0)) hg.continuousOn
  refine ⟨min (g x₀) (1 / 2), lt_min (hPos x₀) (by norm_num), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ max R 0
  · exact (min_le_left _ _).trans (hx₀ (by simpa only [Metric.mem_closedBall, dist_zero_right]))
  · exact (min_le_right _ _).trans (hR ((le_max_left R 0).trans_lt (lt_of_not_ge hx))).le

private theorem uniform_spatial_floor {K : Set Param} (hK : IsCompact K)
    {k : Param → Function3}
    (hSlice : ∀ θ ∈ K, ∃ e > (0 : ℝ), ∀ x, e ≤ k θ x)
    {V : ℝ} (hV : 0 ≤ V) (hDiff : ∀ θ ∈ K, ∀ φ ∈ K, ∀ x, |k θ x - k φ x| ≤ V * ‖θ - φ‖) :
    ∃ δ > (0 : ℝ), ∀ θ ∈ K, ∀ x, δ ≤ k θ x := by
  let g (θ : Param) := sInf (range (k θ))
  have hBelow (θ : Param) (hθ : θ ∈ K) : BddBelow (range (k θ)) := by
    obtain ⟨e, _, he⟩ := hSlice θ hθ
    exact ⟨e, forall_mem_range.mpr he⟩
  have hg (θ : Param) (hθ : θ ∈ K) (x : Space3) : g θ ≤ k θ x :=
    csInf_le (hBelow θ hθ) (mem_range_self x)
  have hPos (θ : Param) (hθ : θ ∈ K) : 0 < g θ := by
    obtain ⟨e, he, hFloor⟩ := hSlice θ hθ
    exact he.trans_le (le_csInf (range_nonempty _) (forall_mem_range.mpr hFloor))
  have hLip : LipschitzOnWith ⟨V, hV⟩ g K := by
    apply LipschitzOnWith.of_le_add_mul
    intro θ hθ φ hφ
    change g θ ≤ g φ + V * dist θ φ
    rw [dist_eq_norm]
    apply sub_le_iff_le_add.mp
    apply le_csInf (range_nonempty _)
    refine forall_mem_range.mpr fun x => ?_
    have h := (le_abs_self _).trans (hDiff θ hθ φ hφ x)
    linarith only [h, hg θ hθ x]
  obtain ⟨δ, hδ, hMin⟩ := hK.exists_forall_le' hLip.continuousOn hPos
  exact ⟨δ, hδ, fun θ hθ x => (hMin θ hθ).trans (hg θ hθ x)⟩

open QG.Scalar.Geometry.Dirichlet in
theorem stationMomentum_floor {K : Set Param} (hK : IsCompact K) (hC : Convex ℝ K)
    (a : Param → Auxiliary 2) (ha : ∀ θ ∈ K, ContDiffAt ℝ 1 a θ) :
    let k := fun θ x => (1:ℝ) + (realizeAux (a θ)).1.1 x
    (∀ θ ∈ K, ∀ n : ℕ, ContDiff ℝ n (realizeAux (a θ)).1.1) →
    (∀ θ ∈ K, ∀ x, 0 < k θ x) →
    (∀ θ ∈ K, Tendsto (k θ) (Bornology.cobounded Space3) (𝓝 1)) →
    ∃ δ > (0:ℝ), ∃ L > (0:ℝ),
      (∀ θ ∈ K, (∀ x, δ ≤ k θ x ∧ k θ x ≤ L) ∧
        ∀ i, StationMomentumWeight (partialD (k θ) i) L) ∧
      ∀ θ ∈ K, ∀ φ ∈ K, (∀ x, |k θ x - k φ x| ≤ L * ‖θ-φ‖) ∧
        ∀ i, StationMomentumWeight (partialD (k θ) i - partialD (k φ) i) (L * ‖θ-φ‖) := by
  intro k hSmooth hPos hEnd
  let f (p : Auxiliary 2) := (realizeAux p).1.1
  let s := slot (false, none)
  let value := scalarDerivativeBCF [] (by simp) ∘L s
  let gradient (i : Axis) := scalarDerivativeBCF [i] (by simp) ∘L s
  have hValueSub (p q : Auxiliary 2) : f (p - q) = f p - f q := by
    change ⇑(value (p - q)) = ⇑(value p) - ⇑(value q)
    rw [map_sub, BoundedContinuousFunction.coe_sub]
  have hGradient (p : Auxiliary 2) (i : Axis) : partialD (f p) i = ⇑(gradient i p) :=
    scalarDerivativeBCF_partialD i (s p)
  have hGradientSub (p q : Auxiliary 2) (i : Axis) :
      partialD (f (p - q)) i = partialD (f p) i - partialD (f q) i := by
    simp only [hGradient, map_sub, BoundedContinuousFunction.coe_sub]
  have hGradK (θ : Param) (i : Axis) : partialD (k θ) i = partialD (f (a θ)) i := by
    funext x
    change partialD (fun y => 1 + f (a θ) y) i x = _
    simp only [partialD, fderiv_const_add]
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn
    (fun θ hθ => (ha θ hθ).continuousAt.continuousWithinAt)
  let extended (r : Param × ℝ) := a r.1
  have hExtended (r : Param × ℝ) (hr : r ∈ K ×ˢ ({0} : Set ℝ)) : ContDiffAt ℝ 1 extended r :=
    (ha r.1 hr.1).comp r contDiffAt_fst
  obtain ⟨V, hV, hLip⟩ := stationVary_lipschitz hK hC isCompact_singleton hExtended
  obtain ⟨C, hCpos, hConformal⟩ := stationMomentum_conformal
  have hDifference (θ : Param) (hθ : θ ∈ K) (φ : Param) (hφ : φ ∈ K) :
      (∀ x, |k θ x - k φ x| ≤ (C * V) * ‖θ - φ‖) ∧
        ∀ i, StationMomentumWeight (partialD (k θ) i - partialD (k φ) i)
          ((C * V) * ‖θ - φ‖) := by
    have hDiffSmooth (n : ℕ) : ContDiff ℝ n (f (a θ - a φ)) := by
      rw [hValueSub]
      exact (hSmooth θ hθ n).sub (hSmooth φ hφ n)
    have hNorm : C * ‖a θ - a φ‖ ≤ (C * V) * ‖θ - φ‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLip θ hθ φ hφ 0 rfl) hCpos.le
    obtain ⟨hVal, hGrad⟩ := hConformal (a θ - a φ) hDiffSmooth
    constructor
    · intro x
      have hSub : k θ x - k φ x = f (a θ - a φ) x := by
        rw [hValueSub]
        change (1 + f (a θ) x) - (1 + f (a φ) x) = f (a θ) x - f (a φ) x
        ring
      rw [hSub]
      exact (hVal x).trans hNorm
    · intro i
      rw [hGradK θ i, hGradK φ i, ← hGradientSub]
      exact (hGrad i).mono hNorm
  obtain ⟨δ, hδ, hFloor⟩ := uniform_spatial_floor hK
    (fun θ hθ => positive_spatial_floor (continuous_const.add (hSmooth θ hθ 1).continuous)
      (hPos θ hθ) (hEnd θ hθ))
    (mul_nonneg hCpos.le hV.le) (fun θ hθ φ hφ => (hDifference θ hθ φ hφ).1)
  let L := max (1 + C * U) (C * V)
  have hL : 0 < L := (mul_pos hCpos hV).trans_le (le_max_right _ _)
  refine ⟨δ, hδ, L, hL, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨hVal, hGrad⟩ := hConformal (a θ) (hSmooth θ hθ)
    have hNorm : C * ‖a θ‖ ≤ C * U := mul_le_mul_of_nonneg_left (hU θ hθ) hCpos.le
    constructor
    · intro x
      refine ⟨hFloor θ hθ x, ?_⟩
      have hx := (le_abs_self (f (a θ) x)).trans ((hVal x).trans hNorm)
      exact (add_le_add le_rfl hx).trans (le_max_left _ _)
    · intro i
      rw [hGradK θ i]
      exact (hGrad i).mono
        (hNorm.trans ((le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _)))
  · intro θ hθ φ hφ
    obtain ⟨hVal, hGrad⟩ := hDifference θ hθ φ hφ
    have hNorm : (C * V) * ‖θ - φ‖ ≤ L * ‖θ - φ‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    exact ⟨fun x => (hVal x).trans hNorm, fun i => (hGrad i).mono hNorm⟩

end QG.Scalar.Measurements.Stations
