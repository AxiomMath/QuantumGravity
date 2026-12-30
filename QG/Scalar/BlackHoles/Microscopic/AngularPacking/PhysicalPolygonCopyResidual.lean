import QG.Canonical.BlackHoles.EmissionSpace
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryBodyHeight

/-! The entire admitted residual multiplier is free of identified clock legs
on the selected body windows. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows)
open private no_clock_iff below_scalar_clock nearestScale_one_le markerBand_le_two
  hardBand_clockFree mul_rpow_le radius_one_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private Windows.radius_lt from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

namespace QG.Scalar.Microscopic.PhysicalPolygonCopyResidual

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {b : Radius} {price : Body.Calibration b} {C e m τ : ℝ} {n : ℕ} {k : Shell n} {σ : Spins n}

private theorem high_clear (hw : Windows s C) (hm : threshold s < m)
    (h : EmissionRest.High c price s e m τ C k σ) :
    clockParticles c (r s.1) k σ = ∅ := by
  classical
  let a := BodyPlacement.nearestScale m
  let b₀ := BodyPlacement.bandLegs c k (Body.filling a)
  let b₁ := BodyPlacement.bandLegs c k (BodyPlacement.markerBand a)
  let b₂ := BodyPlacement.bandLegs c k (Body.hardBand m)
  let b₃ := BodyPlacement.bandLegs c k (BodyPlacement.partnerBand s C)
  have hsc : ∀ j ∈ b₁ ∪ b₂ ∪ b₃, σ j = sc := h.2.1
  have ht : ∀ j ∈ (b₀ ∪ b₁ ∪ b₂ ∪ b₃)ᶜ,
      frequency c (k j) ≤ C * r s.1 ^ (-9 / 10 : ℝ) := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hm1 : 1 ≤ m :=
    (Real.one_le_rpow (radius_one_le s) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le
  have ha : 1 ≤ a := nearestScale_one_le hm1
  apply no_clock_iff.2
  intro j
  by_cases hj₀ : j ∈ b₀
  · have hf : frequency c (k j) ∈ Body.filling a := (Finset.mem_filter.mp hj₀).2
    have hle := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
    exact below_scalar_clock (hf.2.trans_lt (hle.trans_lt (by linarith only [hw.scalarFloor]))) (σ j)
  by_cases hj₁ : j ∈ b₁
  · rw [hsc j (by simp [hj₁])]
    exact below_scalar_clock
      ((markerBand_le_two ha (Finset.mem_filter.mp hj₁).2).trans_lt hw.scalarFloor) sc
  by_cases hj₂ : j ∈ b₂
  · rw [hsc j (by simp [hj₂])]
    exact hardBand_clockFree hw hm (Finset.mem_filter.mp hj₂).2
  by_cases hj₃ : j ∈ b₃
  · rw [hsc j (by simp [hj₃])]
    have hf : frequency c (k j) ∈ BodyPlacement.partnerBand s C :=
      (Finset.mem_filter.mp hj₃).2
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (Windows.radius_lt hw)
      (show (1 / 10 + 2 / 5 : ℝ) < 54 / 100 by norm_num)
    exact below_scalar_clock (hf.2.trans_lt ((mul_rpow_le hw).trans_lt hlt)) sc
  have hlt := Real.rpow_lt_rpow_of_exponent_lt (Windows.radius_lt hw)
    (show (1 / 10 + -9 / 10 : ℝ) < 54 / 100 by norm_num)
  exact below_scalar_clock
    ((ht j (by simp [hj₀, hj₁, hj₂, hj₃])).trans_lt ((mul_rpow_le hw).trans_lt hlt)) (σ j)

/-- Both branches of the literal test retain only particles outside the
carrier selector, regardless of the spin multiplicities of the travelling legs. -/
theorem allowed_clear {initial : ℕ} (hw : Windows s C)
    (h : EmissionRest.Allowed c price s initial e τ C k σ) :
    clockParticles c (r s.1) k σ = ∅ := by
  rcases h with hl | ⟨a, _, ha, hh⟩
  · apply no_clock_iff.2
    intro j
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (Windows.radius_lt hw)
      (show (9 / 20 : ℝ) < 54 / 100 by norm_num)
    exact below_scalar_clock ((hl.2.2.2 j).trans_lt hlt) (σ j)
  · exact high_clear hw ha hh

/-- Every residual field in the canonical quantifier satisfies the screen
at every nonzero coefficient, almost everywhere in the stated product law. -/
theorem clockFree {μ : Measure Mat3} {initial : ℕ} (hw : Windows s C)
    {U : Mat3 × Space3 → x.H.E}
    (hU : EmissionSpace.Residual x price s μ initial e τ C U) :
    ∀ᵐ q ∂μ.prod volume, ClockFree x s (U q) := by
  filter_upwards [hU.2] with q hq
  intro n
  filter_upwards [hq n] with k hk σ hn
  exact allowed_clear hw (hk σ hn).2.2

end QG.Scalar.Microscopic.PhysicalPolygonCopyResidual
