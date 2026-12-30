import QG.Scalar.Measurements.Stations.QuantumFields.StationGaussianGround

/-! The quantitative ground estimate on the cyclic orbit of a Gaussian vacuum. -/

noncomputable section

open QG.ScalarModel QG.Approximation QG.Scalar.Fields
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationGaussianOrbit_phase {H : Hilbert} (o x : H.E)
    (ho : ‖o‖ = 1) (hx : ‖x‖ = 1) (s : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖x - z • o‖ ≤ 2 * ‖x - s • o‖ := by
  by_cases hs : s = 0
  · refine ⟨1, norm_one, ?_⟩
    simpa only [hs, one_smul, zero_smul, sub_zero, hx, ho, mul_one, one_add_one_eq_two]
      using norm_sub_le x o
  · let z := s / (‖s‖ : ℂ)
    have hsNorm : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    have hZ : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hsNorm]
    have hScale : (‖s‖ : ℂ) * z = s := by
      dsimp only [z]
      field_simp [Complex.ofReal_ne_zero.mpr hsNorm]
    have hGap : s - z = ((‖s‖ - 1 : ℝ) : ℂ) * z := by
      push_cast
      rw [sub_mul, hScale, one_mul]
    have hScalar : ‖s - z‖ ≤ ‖x - s • o‖ := by
      rw [hGap, norm_mul, Complex.norm_real, hZ, mul_one]
      have h := abs_norm_sub_norm_le (s • o) x
      rwa [norm_smul, ho, mul_one, hx, norm_sub_rev] at h
    refine ⟨z, hZ, (norm_sub_le_norm_sub_add_norm_sub x (s • o) (z • o)).trans ?_⟩
    rw [← sub_smul, norm_smul, ho, mul_one, two_mul]
    exact add_le_add le_rfl hScalar

/-- On a Gaussian vacuum's cyclic orbit, proximity to the plane's ground
space gives proximity to the same vacuum up to phase. -/
theorem stationGaussianOrbit {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (o x : H.E) (ho : ‖o‖ = 1) (hx : ‖x‖ = 1)
    (hVac : ∀ a, ⟪o, A.W a o⟫_ℂ = (weightG 1 a : ℂ))
    (hOrbit : x ∈ (Submodule.span ℂ (Set.range fun a => A.W a o)).topologicalClosure)
    {d : ℝ} (hd : 0 ≤ d)
    (hPair : ∀ a : PhaseSpace n,
      2 * Real.exp (-(1 + 2 * d) * temp 1 * ‖a‖ ^ 2) ≤
        (⟪x, A.W a x⟫_ℂ).re + (⟪x, A.W (quarter a) x⟫_ℂ).re) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖x - z • o‖ ^ 2 ≤ 4 * (n : ℝ) * d := by
  obtain ⟨u, hGround⟩ := stationGaussianGround A o ho (d := 0) le_rfl (by
    intro a
    simpa only [hVac, Complex.ofReal_re, weightG, quarter_norm, mul_zero, add_zero, neg_mul, one_mul]
      using (two_mul (Real.exp (-(temp 1 * ‖a‖ ^ 2)))).le)
  have hVacGround : o = A.includeGround u := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by simpa only [mul_zero] using hGround) (sq_nonneg _)
  have hUnit : ‖u‖ = 1 := by rw [← A.includeGround.norm_map, ← hVacGround, ho]
  obtain ⟨v, hv⟩ := stationGaussianGround A x hx hd hPair
  let s : ℂ := ⟪u, v⟫_ℂ
  let r := v - s • u
  let y := A.includeGround r
  have hInner : ⟪r, u⟫_ℂ = 0 := by
    apply inner_eq_zero_symm.mp
    change ⟪u, v - s • u⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hUnit]
    simp [s]
  have hWeyl (a : PhaseSpace n) : ⟪y, A.W a o⟫_ℂ = 0 := by
    change ⟪A.includeGround r, A.W a o⟫_ℂ = 0
    rw [hVacGround, A.vacuum, hInner, mul_zero]
  let K := LinearMap.ker (innerSL ℂ y).toLinearMap
  have hSpan : Submodule.span ℂ (Set.range fun a => A.W a o) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact LinearMap.mem_ker.mpr (hWeyl a)
  have hClosed : IsClosed (K : Set H.E) :=
    isClosed_eq (innerSL ℂ y).continuous continuous_const
  have hX : ⟪y, x⟫_ℂ = 0 := closure_minimal hSpan hClosed hOrbit
  have hO : ⟪y, o⟫_ℂ = 0 := by simpa only [A.zero] using hWeyl 0
  have hOrth : ⟪x - s • o, y⟫_ℂ = 0 := by
    apply inner_eq_zero_symm.mp
    rw [inner_sub_right, inner_smul_right, hX, hO, mul_zero, sub_zero]
  have hDiff : x - A.includeGround v = (x - s • o) - y := by
    change x - A.includeGround v = (x - s • o) - A.includeGround (v - s • u)
    rw [map_sub, map_smul, ← hVacGround]
    abel
  have hSq : ‖x - s • o‖ ^ 2 ≤ (n : ℝ) * d := by
    rw [hDiff, norm_sub_sq (𝕜 := ℂ), hOrth] at hv
    simp only [map_zero, mul_zero, sub_zero] at hv
    exact (le_add_of_nonneg_right (sq_nonneg ‖y‖)).trans hv
  obtain ⟨z, hz, hPhase⟩ := stationGaussianOrbit_phase o x ho hx s
  refine ⟨z, hz, ?_⟩
  calc
    ‖x - z • o‖ ^ 2 ≤ (2 * ‖x - s • o‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hPhase 2
    _ = 4 * (‖x - s • o‖ ^ 2) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSq (by norm_num)


end QG.Scalar.Measurements.Stations
