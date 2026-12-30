import QG.Scalar.Scattering.DatedPackets.DatedColourTaylor
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! The cubic remainder for a Stone conjugation on a finite graph chain. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

private theorem stationPulseStoneQuadratic {H : Hilbert} {G : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone G U) (s : ℝ) {v a b c : H.E}
    (hv : Graph G.operator v a) (ha : Graph G.operator a b) (hb : Graph G.operator b c) :
    ‖U s v - (v + ((s:ℂ)*Complex.I) • a - ((s:ℂ)^2 / 2) • b)‖ ≤ |s|^3 * ‖c‖ / 6 := by
  let chain : ℕ → H.E
    | 0 => v
    | 1 => a
    | 2 => b
    | _ => c
  have hGraph (k : ℕ) (hk : k ≤ 2) : Graph G.operator (chain k) (chain (k+1)) := by
    interval_cases k
    · exact hv
    · exact ha
    · exact hb
  have hTaylor := Scattering.datedColour_taylor hU s chain 2 hGraph
  have hSquare : ((s:ℂ)*Complex.I)^2 / 2 = -((s:ℂ)^2 / 2) := by
    rw [mul_pow, Complex.I_sq]
    ring
  norm_num [Finset.sum_range_succ, Nat.factorial, chain] at hTaylor
  rwa [hSquare, neg_smul, ← sub_eq_add_neg] at hTaylor

/-- Expand the inner orbit to quadratic order, then expand the three outer
orbits to the orders needed for a cubic bound. -/
theorem stationPulseConjugate {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) (F : Unitary H H) (s : ℝ) {v a b c d e i j k l : H.E}
    (ha : Graph G.operator v a) (hb : Graph G.operator (F v) b)
    (hc : Graph G.operator a c) (hd : Graph G.operator (F a) d)
    (he : Graph G.operator b e) (hi : Graph G.operator c i)
    (hj : Graph G.operator (F c) j) (hk : Graph G.operator d k)
    (hl : Graph G.operator e l) :
    ‖U (-s) (F (U s v)) - (F v + ((s:ℂ)*Complex.I) • (F a - b) -
      ((s:ℂ)^2 / 2) • (F c - (2:ℂ) • d + e))‖ ≤
      |s|^3 * (‖i‖/6 + ‖j‖/2 + ‖k‖/2 + ‖l‖/6) := by
  let α : ℂ := (s:ℂ)*Complex.I
  let β : ℂ := (s:ℂ)^2 / 2
  let r := U s v - (v + α • a - β • c)
  let r₀ := U (-s) (F v) - (F v - α • b - β • e)
  let r₁ := U (-s) (F a) - F a + α • d
  let r₂ := U (-s) (F c) - F c
  have hαSq : α*α = -(β*2) := by
    dsimp only [α, β]
    rw [← pow_two, mul_pow, Complex.I_sq]
    ring
  have hExpand : U (-s) (F (U s v)) - (F v + α • (F a - b) - β • (F c - (2:ℂ) • d + e)) =
      U (-s) (F r) + r₀ + α • r₁ - β • r₂ := by
    simp only [r, r₀, r₁, r₂, map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul,
      hαSq, neg_smul]
    abel
  have hRight : ‖r‖ ≤ |s|^3 * ‖i‖ / 6 := stationPulseStoneQuadratic hU s ha hc hi
  have hLeft₂ : ‖r₀‖ ≤ |s|^3 * ‖l‖ / 6 := by
    simpa only [r₀, α, β, abs_neg, Complex.ofReal_neg, neg_sq, neg_mul, neg_smul, sub_eq_add_neg]
      using stationPulseStoneQuadratic hU (-s) hb he hl
  have hLeft₁ : ‖r₁‖ ≤ |s|^2 / 2 * ‖k‖ := by
    rw [sq_abs]
    simpa only [r₁, α, neg_sq, Complex.ofReal_neg, neg_mul, neg_smul, sub_neg_eq_add]
      using Fields.rareReturn_stone_taylor hU hd hk (-s)
  have hZero : U 0 (F c) = F c := by
    rw [hU.1]
    change G.bounded (QG.Recognition.wave 0) (F c) = _
    rw [QG.Recognition.waveZero, QG.Recognition.boundedOne]
  have hLeft₀ : ‖r₂‖ ≤ |s| * ‖j‖ := by
    simpa only [r₂, hZero, sub_zero, abs_neg] using Fields.rareReturn_stone_move hU hj 0 (-s)
  have hα : ‖α‖ = |s| := by simp [α, Real.norm_eq_abs]
  have hβ : ‖β‖ = |s|^2 / 2 := by simp [β, norm_pow, Real.norm_eq_abs]
  change ‖U (-s) (F (U s v)) - (F v + α • (F a - b) - β • (F c - (2:ℂ) • d + e))‖ ≤ _
  rw [hExpand]
  calc
    _ ≤ (‖U (-s) (F r)‖ + ‖r₀‖) + ‖α • r₁‖ + ‖β • r₂‖ :=
      (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = ‖r‖ + ‖r₀‖ + |s| * ‖r₁‖ + (|s|^2 / 2) * ‖r₂‖ := by
      rw [(U (-s)).norm_map, F.norm_map, norm_smul, norm_smul, hα, hβ]
    _ ≤ |s|^3 * ‖i‖ / 6 + |s|^3 * ‖l‖ / 6 + |s| * (|s|^2 / 2 * ‖k‖) +
        (|s|^2 / 2) * (|s| * ‖j‖) :=
      add_le_add (add_le_add (add_le_add hRight hLeft₂)
        (mul_le_mul_of_nonneg_left hLeft₁ (abs_nonneg s)))
        (mul_le_mul_of_nonneg_left hLeft₀ (by positivity))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
