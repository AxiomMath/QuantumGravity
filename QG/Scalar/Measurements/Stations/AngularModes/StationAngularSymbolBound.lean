import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSmooth
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSmoothFamily

/-! Uniform upper bounds for the quadratic angular symbol on compact regular sets. -/

noncomputable section

open Filter QG.ScalarModel Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The symbol at a point depends only on the phase germ there. -/
theorem stationAngularSymbol_congr {f g : Function3} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) : stationAngularSymbol f x = stationAngularSymbol g x := by
  simp only [stationAngularSymbol, partialD, h.fderiv_eq (𝕜 := ℝ)]

/-- The angular symbol is uniformly bounded by the square of the frequency bound
on each compact subset of the regular chart. -/
theorem stationAngularSymbolBound {K : Set Space3} (hK : IsCompact K)
    (hs : ∀ x ∈ K, x 0 ≠ 0) :
    ∃ B ≥ (1 : ℝ), ∀ {a : ℝ}, 0 < a → ∀ l u : ℝ, |l| ≤ a → |u| ≤ a →
      ∀ x ∈ K, stationAngularSymbol (stationAngularSlope l u) x ≤ B*a^2 := by
  obtain ⟨z, φ, hz, hφ, hGerms⟩ := stationAngularSmooth hK hs
  let F (q : ℝ × ℝ) (x : Space3) := q.1 * z x + q.2 * φ x
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    ((contDiff_fst.comp contDiff_fst).mul (hz.comp contDiff_snd)).add
      ((contDiff_snd.comp contDiff_fst).mul (hφ.comp contDiff_snd))
  let S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let G (p : (ℝ × ℝ) × Space3) := stationAngularSymbol (F p.1) p.2
  have hG : Continuous G := (stationAngularSymbol_smooth hF).continuous
  obtain ⟨M, hM⟩ := (hS.prod hK).bddAbove_image hG.continuousOn
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro a ha l u hl hu x hx
  let q : ℝ × ℝ := (l/a, u/a)
  have hUnit (r : ℝ) (hr : |r| ≤ a) : r/a ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact hr
  have hPoint : (q, x) ∈ S ×ˢ K := ⟨⟨hUnit l hl, hUnit u hu⟩, hx⟩
  obtain ⟨hzNear, hφNear⟩ := hGerms x hx
  have hNear : F q =ᶠ[𝓝 x] stationAngularSlope q.1 q.2 := by
    filter_upwards [hzNear, hφNear] with y hyz hyφ
    simp only [F, stationAngularSlope, hyz, hyφ]
  have hBound : stationAngularSymbol (stationAngularSlope q.1 q.2) x ≤ max 1 M := by
    rw [← stationAngularSymbol_congr hNear]
    exact (hM (mem_image_of_mem G hPoint)).trans (le_max_right _ _)
  have hlScale : a * q.1 = l := by change a * (l/a) = l; rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  have huScale : a * q.2 = u := by change a * (u/a) = u; rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  calc
    _ = stationAngularSymbol (stationAngularSlope (a * q.1) (a * q.2)) x := by rw [hlScale, huScale]
    _ = a^2 * stationAngularSymbol (stationAngularSlope q.1 q.2) x :=
      stationAngularSymbol_scale q.1 q.2 a x
    _ ≤ max 1 M * a^2 := by
      rw [mul_comm (max 1 M)]
      exact mul_le_mul_of_nonneg_left hBound (sq_nonneg a)

end QG.Scalar.Measurements.Stations
