import QG.Scalar.Measurements.Stations.Cells.StationCellRegular
import Mathlib.Topology.Order.Compact

/-! Uniform profile bounds on compact parameter boxes. -/

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A finite regular family is uniformly bounded on the closed cell for compact parameters
and unit coefficients. -/
theorem stationCellUniform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U K : Set P} {ι : Type} [Fintype ι] {j : ℕ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Fin (j+1) → P × (ι → ℝ) → ℝ → ℝ}
    (h : ∀ k, StationCellRegular (U ×ˢ Set.univ) (f k)) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ a : ι → ℝ, (∑ i, (a i)^2) = 1 →
      ∀ k x, x ∈ StationCellInterval → |f k (p,a) x| ≤ C := by
  let B : Set (ι → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  have hB : IsCompact B := isCompact_Icc
  choose F hF hEval using fun k => (h k).2 0
  have hBound (k : Fin (j + 1)) : ∃ c ≥ (0:ℝ), ∀ q ∈ K ×ˢ B, ‖F k q‖ ≤ c := by
    have hCont : ContinuousOn (F k) (K ×ˢ B) := by
      intro q hq
      exact (hF k q ⟨hKU hq.1, Set.mem_univ _⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc⟩ := (hK.prod hB).bddAbove_image hCont.norm
    exact ⟨max c 0, le_max_right _ _, fun q hq => (hc ⟨q, hq, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hBoundC using hBound
  let Cmax := Finset.univ.sup' Finset.univ_nonempty C
  have hmax (k : Fin (j + 1)) : C k ≤ Cmax := Finset.le_sup' C (Finset.mem_univ k)
  refine ⟨Cmax, (hC 0).trans (hmax 0), fun p hp a ha k x hx => ?_⟩
  have hcoord (i : ι) : |a i| ≤ 1 := by
    have hi : (a i)^2 ≤ ∑ i', (a i')^2 :=
      Finset.single_le_sum (fun i' _ => sq_nonneg (a i')) (Finset.mem_univ i)
    rw [ha] at hi
    exact (sq_le_one_iff_abs_le_one (a i)).mp hi
  have haB : a ∈ B :=
    ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
  have hval : F k (p,a) ⟨x, hx⟩ = f k (p,a) x := by
    simpa only [iteratedDeriv_zero] using hEval k (p,a) ⟨hKU hp, Set.mem_univ _⟩ ⟨x, hx⟩
  calc
    _ = ‖F k (p,a) ⟨x, hx⟩‖ := by rw [hval, Real.norm_eq_abs]
    _ ≤ ‖F k (p,a)‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ C k := hBoundC k (p,a) ⟨hp, haB⟩
    _ ≤ Cmax := hmax k

end QG.Scalar.Measurements.Stations
