import QG.Scalar.Fields.Returns.Sharp.SharpReturnGraphTests
import QG.Canonical.FactorBounds
import QG.Spectral.Interpolate

/-! The inverse principal product and the small graph-order losses that
the closing tests can absorb. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

/-- The input exponent exceeds the output exponent by an arbitrarily
small prescribed amount. -/
def SmallGraphLoss {H : Hilbert} (A : Spectrum H) (U : Unitary H H) : Prop :=
  ∀ p ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ u z, Graph (A.power (p+ε)) u z → A.graphBound p (U u) (C*‖z‖)

/-- Two successive pulls each use half of the allowed loss. -/
theorem SmallGraphLoss.trans {H : Hilbert} {A : Spectrum H} {U V : Unitary H H}
    (hU : SmallGraphLoss A U) (hV : SmallGraphLoss A V) :
    SmallGraphLoss A (U.trans V) := by
  intro p hp ε hε
  obtain ⟨C,hC,hCompV⟩ := hV p hp (ε/2) (half_pos hε)
  obtain ⟨D,hD,hCompU⟩ := hU (p+ε/2)
    (add_nonneg hp (half_pos hε).le) (ε/2) (half_pos hε)
  refine ⟨C*D,mul_nonneg hC hD,fun u z hz => ?_⟩
  have hsum : p+ε/2+ε/2 = p+ε := by ring
  obtain ⟨v,hv,hvn⟩ := hCompU u z (by rwa [hsum])
  obtain ⟨w,hw,hwn⟩ := hCompV (U u) v hv
  exact ⟨w,hw,hwn.trans ((mul_le_mul_of_nonneg_left hvn hC).trans_eq (mul_assoc _ _ _).symm)⟩

/-- A fixed additive loss on higher graphs supplies every small loss on
a fixed lower graph by interpolation with the Hilbert-space bound. -/
theorem smallGraphLoss_of_fixedAdditive {H : Hilbert} {A : Spectrum H} {U : Unitary H H}
    (hA : A.nonnegative) {d : ℝ} (hd : 0 ≤ d)
    (hHigh : ∀ r ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ u z,
      Graph (A.power (r+d)) u z → A.graphBound r (U u) (C*‖z‖)) :
    SmallGraphLoss A U := by
  intro p hp ε hε
  let r := 1+p+d*p/ε
  have hr : 0 < r := by dsimp [r]; positivity
  have hpr : p ≤ r := by dsimp [r]; linarith [div_nonneg (mul_nonneg hd hp) hε.le]
  have ht : p/r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hp hr.le,(div_le_one₀ hr).mpr hpr⟩
  obtain ⟨C,_,hCompare⟩ := hHigh r hr.le
  let D := max 1 C
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hU : ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ D :=
    U.toLinearIsometry.norm_toContinuousLinearMap_le.trans (le_max_left _ _)
  have h := powerGraphBoundInterpolate A A hA hA (add_nonneg hr.le hd) hr.le
    U.toLinearIsometry.toContinuousLinearMap hD hU (fun u z hz => by
      obtain ⟨v,hv,hvn⟩ := hCompare u z hz
      exact ⟨v,hv,hvn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩)
    (p/r) ht
  have hLoss : (r+d)*(p/r) ≤ p+ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hr).mpr
    have hAux : ε*r = ε*(1+p)+d*p := by
      dsimp [r]
      field_simp
    nlinarith [mul_nonneg hε.le (add_nonneg zero_le_one hp)]
  refine ⟨D,hD,fun u z hz => ?_⟩
  obtain ⟨w,hw,hwn⟩ := powerMono hA hLoss hz
  obtain ⟨v,hv,hvn⟩ := h u w hw
  rw [mul_div_cancel₀ _ hr.ne'] at hv
  exact ⟨v,hv,hvn.trans (mul_le_mul_of_nonneg_left hwn hD)⟩

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The exact factor order required by the unchanged closing enclosure.
The late inverse and its global (5/3) loss are absent. -/
theorem sharpReturn_principalInverse_smallLoss
    (hRadial : SmallGraphLoss x.F.energy f.radial.symm)
    (hRegular : SmallGraphLoss x.F.energy f.regular.symm)
    (hPlacement : SmallGraphLoss x.F.energy f.placement.symm) :
    SmallGraphLoss x.F.energy ((f.radial.symm.trans f.regular.symm).trans f.placement.symm) :=
  (hRadial.trans hRegular).trans hPlacement

/-- Use a fixed strict incident margin and keep enough order for both
the closing test and the order-one first-kick cutoff. -/
theorem sharpReturn_principalInverse_with_slack {p j : ℝ} (hp : 0 ≤ p)
    (hj : p < 5*j/3)
    (hPrincipal : SmallGraphLoss x.F.energy
      ((f.radial.symm.trans f.regular.symm).trans f.placement.symm)) :
    ∃ ε > (0 : ℝ), 0 ≤ j-ε ∧ 0 ≤ 1-ε ∧
      p+ε < 5*(j-ε)/3 ∧ 1 < 5*(1-ε)/3 ∧
      (∃ C ≥ (0 : ℝ), ∀ u z, Graph (x.F.energy.power j) u z →
        x.F.energy.graphBound (j-ε)
          (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖)) ∧
      (∃ C ≥ (0 : ℝ), ∀ u z, Graph (x.F.energy.power 1) u z →
        x.F.energy.graphBound (1-ε)
          (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖)) := by
  obtain ⟨ε,hε,hjε,h1ε,hjMargin,h1Margin⟩ := sharpReturn_exists_graphSlack hp hj
  refine ⟨ε,hε,hjε,h1ε,hjMargin,h1Margin,?_,?_⟩
  · simpa only [sub_add_cancel,LinearIsometryEquiv.trans_apply] using hPrincipal (j-ε) hjε ε hε
  · simpa only [sub_add_cancel,LinearIsometryEquiv.trans_apply] using hPrincipal (1-ε) h1ε ε hε

end QG.Scalar.Fields
