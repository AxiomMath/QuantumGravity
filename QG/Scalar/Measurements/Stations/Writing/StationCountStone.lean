import QG.Recognition.Stone
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLiftLadders

/-! Strong ladder difference quotients from two real Stone graph bounds. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition

set_option autoImplicit false

private theorem stationStoneQuotient {H : Hilbert} {B : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone B U) (v : H.E)
    (h : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖U t v - v‖ ≤ C * |t|) :
    ∃ w, Graph B.operator v w ∧
      Tendsto (fun t : ℝ => t⁻¹ • (U t v - v)) (𝓝[≠] 0) (𝓝 (Complex.I • w)) := by
  have hDom : v ∈ B.operator.domain := by
    obtain ⟨C, hC⟩ := h
    apply (derivativeDomain B hU.1 v).mpr
    refine ⟨C ^ 2, Eventually.frequently ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with t ht ht₀
    have hn : t ≠ 0 := ht₀
    have hQuotient : ‖t⁻¹ • (U t v - v)‖ ≤ C := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr hn), mul_comm]
      exact ht
    exact pow_le_pow_left₀ (norm_nonneg _) hQuotient 2
  let w := B.operator ⟨v,hDom⟩
  have hw : Graph B.operator v w := ⟨hDom, rfl⟩
  have hZero : U 0 v = v := by
    rw [hU.1]
    change B.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  exact ⟨w, hw, by
    simpa only [zero_add, hZero] using ((hU.2 v w).mpr hw).tendsto_slope_zero⟩

theorem stationCountStone {H : Hilbert} {S : Sectors H} {f : Amp}
    (L₀ : QG.Scalar.Laboratory.OneDateLadder S f) (v : H.E)
    (hx : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖S.displacement (t • f) v - v‖ ≤ C*|t|)
    (hy : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ‖S.displacement (t • (Complex.I • f)) v - v‖ ≤ C*|t|) :
    ∃ a b, L₀.graph v a b ∧
       Tendsto (fun t : ℝ => t⁻¹ • ((-1/2:ℂ) •
         ((S.displacement (t • f) v - v) +
            Complex.I • (S.displacement (t • (Complex.I • f)) v - v))))
         (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨x, hxGraph, hxLimit⟩ := stationStoneQuotient L₀.horizontal v hx
  obtain ⟨y, hyGraph, hyLimit⟩ := stationStoneQuotient L₀.vertical v hy
  refine ⟨(1/2 : ℂ) • (y - Complex.I • x), (1/2 : ℂ) • (y + Complex.I • x),
    ⟨x, y, hxGraph, hyGraph, rfl, rfl⟩, ?_⟩
  have hLimit := (hxLimit.add (hyLimit.const_smul Complex.I)).const_smul (-1/2 : ℂ)
  have hOutput : (-1/2 : ℂ) • (Complex.I • x + Complex.I • (Complex.I • y)) =
      (1/2 : ℂ) • (y - Complex.I • x) := by
    rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
    module
  rw [hOutput] at hLimit
  refine hLimit.congr fun t => ?_
  rw [smul_comm (t⁻¹ : ℝ) (-1/2 : ℂ), smul_add (t⁻¹ : ℝ), smul_comm (t⁻¹ : ℝ) Complex.I]

end QG.Scalar.Measurements.Stations
