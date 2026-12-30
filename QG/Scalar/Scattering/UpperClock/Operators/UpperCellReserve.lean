import QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
import QG.Scalar.Scattering.Reserves.CellProfile

/-! The constructed upper-cell group fixes both canonical reserve shape ranges. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay LogMass Recognition QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable {p : Packets x} {A : CollisionData} {full : Bool} {width : ℕ → Option ℝ}

private theorem numberAt_zero_of_other_occupation (x : Realized c) {n k : ℕ} (hk : k ≠ n)
    {v : x.H.E} (hv : ∀ l ≠ n, x.F.wave l v =ᵐ[volume] 0) :
    CellFrame.numberAt x k v = 0 := by
  apply Boson.wave_eq_zero x.F
  intro l
  by_cases hl : l = k
  · subst l
    filter_upwards [x.F.count {(k : ℝ)} (measurableSet_singleton _) k v, hv k hk] with z hz hw
    change x.F.wave k (CellFrame.numberAt x k v) z = 0
    rw [CellFrame.numberAt, hz, hw]
    simp
  · have hnon : (l : ℝ) ∉ ({(k : ℝ)} : Set ℝ) := by simpa only [Set.mem_singleton_iff, Nat.cast_inj] using hl
    filter_upwards [x.F.count {(k : ℝ)} (measurableSet_singleton _) l v] with z hz
    change x.F.wave l (CellFrame.numberAt x k v) z = 0
    rw [CellFrame.numberAt, hz, ite_eq_right hnon]

/-- Both reserve families are orthogonal to the two and three-particle frame ranges. -/
theorem reserve_numberAt_zero (V : CellReserve.Data x M ϑ) (j k : ℕ) (hk : k < 4) :
    CellFrame.numberAt x k * V.R j = 0 := by
  let Q := CellFrame.numberAt x k
  have h4 : V.fourSpace j ≤ Q.ker := by
    intro v hv
    rw [CellReserve.Data.fourSpace] at hv
    split at hv
    next h =>
      have hRange := ((V.four j h).lane.exactRange v).mp hv
      exact numberAt_zero_of_other_occupation x (Nat.ne_of_lt hk) hRange.1
    next _ =>
      have hzero : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hzero]
      exact Q.ker.zero_mem
  have hlarge (m : ℕ) : V.largeSpace j m ≤ Q.ker := by
    intro v hv
    rw [CellReserve.Data.largeSpace] at hv
    split at hv
    next h =>
      have hRange := ((V.large j m h.1 h.2).lane.exactRange v).mp hv
      exact numberAt_zero_of_other_occupation x (by omega : k ≠ m+4) hRange.1
    next _ =>
      have hzero : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hzero]
      exact Q.ker.zero_mem
  have hSpace : V.space j ≤ Q.ker := Submodule.topologicalClosure_minimal _
    (sup_le h4 (iSup_le hlarge)) Q.isClosed_ker
  apply ContinuousLinearMap.ext
  intro v
  change Q (V.R j v) = 0
  apply hSpace
  exact (V.space j).starProjection_apply_mem v

theorem protectedSpace_reserve (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X)
    (j : ℕ) : protectedSpace V F j * V.R j = V.R j := by
  have hN (n : ℕ) : IsSelfAdjoint (CellFrame.numberAt x n) :=
    x.F.number.symm _ (measurableSet_singleton _)
  have hPa : F.Pa * CellFrame.numberAt x 3 = F.Pa := by
    have h := congrArg star F.activeCount
    simpa only [star_mul, (hN 3).star_eq, F.activeProjection.1.star_eq] using h
  have hPb : F.Pb * CellFrame.numberAt x 2 = F.Pb := by
    have h := congrArg star F.pairCount
    simpa only [star_mul, (hN 2).star_eq, F.pairProjection.1.star_eq] using h
  have hPaR : F.Pa * V.R j = 0 := by
    rw [← hPa, mul_assoc, reserve_numberAt_zero V j 3 (by decide), mul_zero]
  have hPbR : F.Pb * V.R j = 0 := by
    rw [← hPb, mul_assoc, reserve_numberAt_zero V j 2 (by decide), mul_zero]
  rw [protectedSpace, add_mul, mul_assoc, add_mul, hPaR, hPbR, add_zero, mul_zero,
    zero_add, (V.projection j).2]

private theorem reserve_fixed_of_mem (V : CellReserve.Data x M ϑ) (j : ℕ) {v : x.H.E}
    (hv : v ∈ V.space j) : V.R j v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

private theorem upperCellGroup_fixes_reserve (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (t : ℝ) {v : x.H.E}
    (hR : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (hv : v ∈ V.space j) :
    (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t v = v := by
  have h := congrArg (fun S : Op x.H => S v) (protectedSpace_reserve V F j)
  change protectedSpace V F j (V.R j v) = V.R j v at h
  rw [reserve_fixed_of_mem V j hv] at h
  simpa only [h] using upperCellGroup_fixes_protected g F hc T hT j hK t v hR

/-- The four-graviton shape lane is fixed by the finite-cell unitary at every time. -/
theorem upperCellGroup_fixes_four (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (t : ℝ) {v : x.H.E}
    (hR : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (hv : v ∈ V.fourSpace j) :
    (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t v = v :=
  upperCellGroup_fixes_reserve g F hc T hT j hK t hR
    (Submodule.le_topologicalClosure _ ((le_sup_left : V.fourSpace j ≤ _ ) hv))

/-- Each large-count shape lane is fixed by the same finite-cell unitary at every time. -/
theorem upperCellGroup_fixes_large (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j m : ℕ) (hK : CollisionCellBound x M j) (t : ℝ) {v : x.H.E}
    (hR : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (hv : v ∈ V.largeSpace j m) :
    (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t v = v :=
  upperCellGroup_fixes_reserve g F hc T hT j hK t hR
    (Submodule.le_topologicalClosure _ ((le_sup_right : (⨆ m, V.largeSpace j m) ≤ _)
      ((le_iSup (fun m => V.largeSpace j m) m) hv)))

end QG.Canonical.UpperClock
