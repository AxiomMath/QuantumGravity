import QG.Scalar.Scattering.Shifts.HardShiftGatedOperator

/-! Exact occupation support of the gated hard-shift raising and lowering maps. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private liftSectors from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private hardShiftGatedRaising_series gatedShiftBlock gatedShiftBlock_smul
  gatedShiftBlock_smul_right from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator

private theorem fastShift_cut_count_wave {c : Constants} {x : Realized c}
    (B : ℝ) (N m n : ℕ) (u : x.H.E) :
    x.F.wave m (LowerClock.cut x B N (x.F.number.P {(n : ℝ)} u)) =ᵐ[volume]
      x.F.wave m (LowerClock.cut x B N (if m = n then u else 0)) := by
  have hz : x.F.wave m (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul, liftSectors] using (liftSectors x).wave_smul m (0 : ℂ) (0 : x.H.E)
  filter_upwards [LowerClock.cut_wave x B N m (x.F.number.P {(n : ℝ)} u),
    LowerClock.cut_wave x B N m (if m = n then u else 0),
    x.F.count {(n : ℝ)} (measurableSet_singleton _) m u, hz] with k hleft hright hcount hzero
  rw [hleft, hright, hcount]
  by_cases h : m = n
  · simp [h]
  · simp [h, hzero]

/-- Gated raising intertwines each exact number projection with the
projection on the succeeding occupation. -/
theorem fastShift_raise_count {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass / 2) (n : ℕ) :
    let R : Op x.H := hardShiftGatedRaising hB hb
    R * x.F.number.P {(n : ℝ)} = x.F.number.P {((n+1 : ℕ) : ℝ)} * R := by
  intro R
  let P := x.F.number.P {(n : ℝ)}
  let Q := x.F.number.P {((n+1 : ℕ) : ℝ)}
  have hQ : IsSelfAdjoint Q := x.F.number.symm _ (measurableSet_singleton _)
  have hBlock (k : ℕ) (u v : x.H.E) :
      gatedShiftBlock hB hb k (P u) v = gatedShiftBlock hB hb k u (Q v) := by
    have hleft : gatedShiftBlock hB hb k (P u) v =
        gatedShiftBlock hB hb k (if 2+k = n then u else 0) v :=
      lowerClock_shiftLift_congr _ k (fastShift_cut_count_wave B (k+3) (2+k) n u)
        EventuallyEq.rfl
    have hright : gatedShiftBlock hB hb k u (Q v) =
        gatedShiftBlock hB hb k u (if 3+k = n+1 then v else 0) :=
      lowerClock_shiftLift_congr _ k EventuallyEq.rfl
        (fastShift_cut_count_wave B (k+3) (3+k) (n+1) v)
    have hmatch : 3+k = n+1 ↔ 2+k = n := by omega
    rw [hleft, hright]
    simp only [hmatch]
    split_ifs
    · rfl
    · have hzeroLeft : gatedShiftBlock hB hb k 0 v = 0 := by
        simpa only [zero_smul, zero_mul] using gatedShiftBlock_smul hB hb k 0 u v
      have hzeroRight : gatedShiftBlock hB hb k u 0 = 0 := by
        simpa only [zero_smul, map_zero, zero_mul] using gatedShiftBlock_smul_right hB hb k 0 u v
      exact hzeroLeft.trans hzeroRight.symm
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change ⟪v, R (P u)⟫_ℂ = ⟪v, Q (R u)⟫_ℂ
  rw [← Q.adjoint_inner_left, hQ.adjoint_eq]
  change ⟪v, hardShiftGatedRaising hB hb (P u)⟫_ℂ =
    ⟪Q v, hardShiftGatedRaising hB hb u⟫_ℂ
  rw [hardShiftGatedRaising_series, hardShiftGatedRaising_series]
  exact tsum_congr fun k => hBlock k u v

/-- Raising takes an exact occupation input to the succeeding occupation. -/
theorem fastShift_raise_sharp {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass / 2) {n : ℕ} {u : x.H.E}
    (hu : x.F.number.P {(n : ℝ)} u = u) :
    x.F.number.P {((n+1 : ℕ) : ℝ)} (hardShiftGatedRaising hB hb u) =
      hardShiftGatedRaising hB hb u := by
  have he := DFunLike.congr_fun (fastShift_raise_count (x := x) hB hb n) u
  simpa only [mul_apply_eq_comp, hu] using he.symm

/-- The Hilbert adjoint takes the succeeding occupation back to the
preceding occupation. -/
theorem fastShift_lower_sharp {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass / 2) {n : ℕ} {u : x.H.E}
    (hu : x.F.number.P {((n+1 : ℕ) : ℝ)} u = u) :
    x.F.number.P {(n : ℝ)} ((hardShiftGatedRaising hB hb).adjoint u) =
      (hardShiftGatedRaising hB hb).adjoint u := by
  have hp := (x.F.number.symm {(n : ℝ)} (measurableSet_singleton _)).star_eq
  have hq := (x.F.number.symm {((n+1 : ℕ) : ℝ)} (measurableSet_singleton _)).star_eq
  have he := congrArg star (fastShift_raise_count (x := x) hB hb n)
  simp only [star_mul, hp, hq, star_eq_adjoint] at he
  simpa only [mul_apply_eq_comp, hu] using DFunLike.congr_fun he u

end QG.Scalar.Scattering
