import QG.Scalar.Integration.Splitting.RegisteredGroupSpectatorRow
import QG.Scalar.Integration.Splitting.RegisteredGroupSectionCuts
import QG.Scalar.Integration.Splitting.RegisteredGroupScaling
import QG.Scalar.Integration.Splitting.RegisteredGroupCount
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockBlock
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! The two orientations of a physical replacement after cutting both
ends to the occupied count interval. The one-leg input below this
interval vanishes before the group test. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering Recognition
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {out : Bool} {N : ℕ}

def AnchorPair (x : Realized c) (out : Bool) (N : ℕ) (T : Op x.H) : Prop :=
  let P := x.F.number.P (Ioc 4 (N : ℝ))
  let act := FieldAction out (groupFamilies x) (groupFamilies x)
  act (P * T * P) ∧ act (P * T.adjoint * P)

theorem AnchorPair.sum {ι : Type*} (s : Finset ι) (T : ι → Op x.H)
    (h : ∀ i ∈ s, AnchorPair x out N (T i)) : AnchorPair x out N (∑ i ∈ s, T i) := by
  simp only [AnchorPair, map_sum, Finset.mul_sum, Finset.sum_mul]
  exact ⟨FieldAction.sum s _ fun i hi => (h i hi).1,
    FieldAction.sum s _ fun i hi => (h i hi).2⟩

theorem AnchorPair.smul {T : Op x.H} (h : AnchorPair x out N T) (z : ℂ) :
    AnchorPair x out N (z • T) := by
  simp only [AnchorPair, map_smulₛₗ, mul_smul_comm, smul_mul_assoc]
  exact ⟨h.1.smul _, h.2.smul _⟩

theorem AnchorPair.scaling {T : Op x.H} (h : AnchorPair x out N T) {s : ℝ} (hs : 0 < s) :
    let U := unitaryOp (x.F.scaling s)
    AnchorPair x out N (U.adjoint * T * U) := by
  intro U
  have he : (U.adjoint * T * U).adjoint = U.adjoint * T.adjoint * U := by
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star, mul_assoc]
  exact ⟨groupScaling hs measurableSet_Ioc T h.1,
    he.symm ▸ groupScaling hs measurableSet_Ioc T.adjoint h.2⟩

private theorem anchorCount_group (x : Realized c) (out : Bool) (N : ℕ) :
    FieldAction out (groupFamilies x) (groupFamilies x) (x.F.number.P (Ioc 4 (N : ℝ))) := by
  let E := x.F.number
  have hc : E.P (Ioi 4) = 1 - E.P (Iic 4) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sub_apply, one_apply_eq_self, ← compl_Iic]
    exact eq_sub_of_add_eq' (outer_projection_compl E measurableSet_Iic v)
  have h₄ : FieldAction out (groupFamilies x) (groupFamilies x) (E.P (Iic 4)) := by
    simpa only [Nat.cast_ofNat] using groupFamilies_number x 4 out
  change FieldAction out _ _ (E.P (Ioc 4 (N : ℝ)))
  rw [show Ioc (4:ℝ) N = Ioi 4 ∩ Iic (N : ℝ) from rfl,
    E.inter _ _ measurableSet_Ioi measurableSet_Iic, hc]
  exact ((FieldAction.one out _).sub h₄).mul (groupFamilies_number x N out)

/-- For one incoming active leg compactness is automatic at fixed
momentum. The spectator representation keeps the original weights. -/
theorem anchorLeg_pair (x : Realized c) (out : Bool) (N : ℕ) {k n : ℕ}
    (T : Lp ℂ 2 (dm (1+n)) →L[ℂ] Lp ℂ 2 (dm (k+1+n))) (hT : GroupLegCuts c T) :
    AnchorPair x out N (hardFockCollision x.F T) := by
  let P := x.F.number.P (Ioc 4 (N : ℝ))
  by_cases hn : 2 ≤ 1+n
  · obtain ⟨A, hA, hCut⟩ := groupLeg_sections c T hT
    have hCompact : ∀ᵐ z ∂dm n, CompactGroupRow c (k := 0) (l := k) (A z) :=
      hCut.mono fun z hz => groupSingle_compact c (A z) hz
    obtain ⟨ha, hb⟩ := groupSpectator_pair x out T A hA hCompact hn (by omega)
    have hp := anchorCount_group x out N
    exact ⟨(hp.mul ha).mul hp, (hp.mul hb).mul hp⟩
  · let R := hardFockCollision x.F T
    let Q := x.F.number.P {((1+n : ℕ) : ℝ)}
    have hQ : R * Q = R := (hardFockCollision_count x.F T).2
    have hZero : Q * P = 0 := by
      have he : ({((1+n : ℕ) : ℝ)} : Set ℝ) ∩ Ioc 4 N = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨rfl, hc, _⟩
        exact (not_lt_of_ge (by exact_mod_cast (show 1+n ≤ 4 by omega))) hc
      unfold Q P
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Ioc, he]
      exact ContinuousLinearMap.ext fun v => (lawZero _ MeasurableSet.empty v).mp measure_empty
    have hr : R * P = 0 := by rw [← hQ, mul_assoc, hZero, mul_zero]
    have hl : P * R.adjoint = 0 := by
      have hp : star P = P := x.F.number.symm _ measurableSet_Ioc
      simpa only [← ContinuousLinearMap.star_eq_adjoint, star_mul, hp, star_zero]
        using congrArg star hr
    have h : FieldAction out (groupFamilies x) (groupFamilies x) (0 : Op x.H) := by
      simpa only [sub_self] using (FieldAction.one out (groupFamilies x)).sub (FieldAction.one out _)
    change FieldAction out _ _ (P * R * P) ∧ FieldAction out _ _ (P * R.adjoint * P)
    rw [mul_assoc P R, hr, hl, mul_zero, zero_mul]
    exact ⟨h, h⟩

end QG.Scalar.Integration.RegisteredSplitting
