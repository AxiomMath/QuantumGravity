import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperReserveWidth
import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection

/-! The high-count restriction of the actual upper compression and its
bounded physical energy commutator. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Scattering

open QG.ScalarModel QG.Recognition QG.Canonical QG.Spectral
open CellReserve RadialDelay LogMass UpperClock
open private reserveDataLane reserveDataLane_closed reserveDataProjection reserveData_single
  reserveCountOnly_count from QG.Scalar.Scattering.Reserves.ReserveDataDecay
open private number_projection_event from QG.Scalar.Scattering.UpperClock.Operators.UpperProtected
open private delayLI_number_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection
open private CellReserve.Data.largeClosed from QG.Canonical.CellReserve
open private projection_norm_le_one from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion
open private cellValue cellValue_bb from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperReserveWidth

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {X : Op x.H}

private theorem projection_eq_of_range_eq {U D : Submodule ℂ x.H.E}
    [U.HasOrthogonalProjection] [D.HasOrthogonalProjection] (h : U = D) :
    U.starProjection = D.starProjection := by
  subst D
  rfl

private theorem largeReserve_eq_countProjection (V : CellReserve.Data x M ϑ)
    (i m : ℕ) (hm : 4 < m + 4) :
    reserveDataProjection V i (m + 4) = V.Rlarge i m := by
  let U := reserveDataLane V i (m + 4)
  let D := V.largeSpace i m
  let : CompleteSpace U := (reserveDataLane_closed V i (m + 4)).completeSpace_coe
  let : CompleteSpace D := (CellReserve.Data.largeClosed V i m).completeSpace_coe
  change U.starProjection = D.starProjection
  apply projection_eq_of_range_eq
  simp [U, D, reserveDataLane, hm, show m ≠ 0 by omega]

private theorem reserve_restrict_large (V : CellReserve.Data x M ϑ) (i m : ℕ) (hm : 4 < m + 4) :
    V.R i * CellFrame.numberAt x (m + 4) = V.Rlarge i m * CellFrame.numberAt x (m + 4) := by
  apply ContinuousLinearMap.ext
  intro v
  change V.R i (CellFrame.numberAt x (m + 4) v) =
    V.Rlarge i m (CellFrame.numberAt x (m + 4) v)
  exact (reserveData_single V i (m + 4) (reserveCountOnly_count x (m + 4) v)).trans
    (DFunLike.congr_fun (largeReserve_eq_countProjection V i m hm)
      (CellFrame.numberAt x (m + 4) v))

private theorem numberAt_mul_ne (x : Realized c) {k l : ℕ} (h : k ≠ l) :
    CellFrame.numberAt x k * CellFrame.numberAt x l = 0 := by
  have hn : (l : ℝ) ∉ ({(k : ℝ)} : Set ℝ) := by
    simp only [mem_singleton_iff, Nat.cast_inj]
    exact Ne.symm h
  change x.F.number.P {(k : ℝ)} * CellFrame.numberAt x l = 0
  rw [number_projection_event x l (measurableSet_singleton _), ite_eq_right hn]

private theorem frame_kills_high_count (F : CellFrame.Data x M X) {n : ℕ} (hn : 4 < n) :
    (F.Pa + F.Pb) * CellFrame.numberAt x n = 0 := by
  have hN (n : ℕ) : IsSelfAdjoint (CellFrame.numberAt x n) :=
    x.F.number.symm _ (measurableSet_singleton _)
  have ha : F.Pa * CellFrame.numberAt x 3 = F.Pa := by
    simpa only [star_mul, (hN 3).star_eq, F.activeProjection.1.star_eq]
      using congrArg star F.activeCount
  have hb : F.Pb * CellFrame.numberAt x 2 = F.Pb := by
    simpa only [star_mul, (hN 2).star_eq, F.pairProjection.1.star_eq]
      using congrArg star F.pairCount
  have ha0 : F.Pa * CellFrame.numberAt x n = 0 := by
    rw [← ha, mul_assoc, numberAt_mul_ne x (by omega : 3 ≠ n), mul_zero]
  have hb0 : F.Pb * CellFrame.numberAt x n = 0 := by
    rw [← hb, mul_assoc, numberAt_mul_ne x (by omega : 2 ≠ n), mul_zero]
  rw [add_mul, ha0, hb0, add_zero]

/-- On the exact count above the delay support, only the large reserve
projection of that count survives in the complement. -/
theorem upper_compress_high_number (d : Design c M) (V : CellReserve.Data x M ϑ)
    (F : CellFrame.Data x M X) (i m : ℕ) (hm : 4 < m + 4)
    (hHigh : ⌊(1 + M.edge (i + 1)) ^ 4⌋₊ < m + 4) :
    compress d V F i * CellFrame.numberAt x (m + 4) =
      (1 - V.Rlarge i m) * CellFrame.numberAt x (m + 4) := by
  let N := CellFrame.numberAt x (m + 4)
  let P := protectedSpace V F i
  let L := LI x d i
  have hP : Commute P N := (upperCompression_count (d := d) (V := V) F
    i _ (measurableSet_singleton _)).1
  have hC : Commute (1 - P) N := (Commute.one_left N).sub_left hP
  have hL : L * N = 0 := delayLI_number_zero x d i (m + 4)
    (fun h => (not_le_of_gt hHigh) (Finset.mem_Icc.mp h).2)
  have hR : P * N = V.Rlarge i m * N := by
    change (cellProjection x M i * (F.Pa + F.Pb) + V.R i) * N = _
    rw [add_mul, mul_assoc, frame_kills_high_count F hm, mul_zero, zero_add,
      reserve_restrict_large V i m hm]
  change (1 - L) * (1 - P) * N = (1 - V.Rlarge i m) * N
  calc
    _ = N * (1 - P) := by rw [mul_assoc, hC.eq, ← mul_assoc, sub_mul, one_mul, hL, sub_zero]
    _ = _ := by rw [← hC.eq, sub_mul, hR, ← sub_mul]

private theorem cellEnergy_commutes_number (x : Realized c) (M : UpperMesh) (i n : ℕ) :
    Commute (x.F.energy.bounded (fun e => if e ∈ cellEvent c M i then (e : ℂ) else 0))
      (CellFrame.numberAt x n) := by
  let a (e : ℝ) : ℂ := if e ∈ cellEvent c M i then (e : ℂ) else 0
  have ha : IsBoundedBorel a := by
    have he : a = fun e => (cellValue c M i e : ℂ) := by
      funext e
      simp only [a, cellValue]
      split_ifs <;> simp
    rw [he]
    exact cellValue_bb c M i
  let A := x.F.energy.bounded a
  let N := CellFrame.numberAt x n
  apply ContinuousLinearMap.ext
  intro v
  change A (N v) = N (A v)
  apply wave_extensionality x.F
  intro l
  have hN (u : x.H.E) : x.F.wave l (N u) =ᵐ[volume]
      (fun k => if (l : ℝ) ∈ ({(n : ℝ)} : Set ℝ) then x.F.wave l u k else 0) :=
    x.F.count _ (measurableSet_singleton _) l u
  filter_upwards [fock_energy_bounded_wave x.F ha l (N v), fock_energy_bounded_wave x.F ha l v,
    hN v, hN (A v)] with k hAv hA hNv hNA
  rw [hAv, hNA, hNv, hA]
  split_ifs <;> simp

/-- The commutator of the actual compression and the bounded physical
cell energy on the exact high occupation has the installed lane width. -/
theorem upper_compress_high_energy_commutator (d : Design c M) (V : CellReserve.Data x M ϑ)
    (F : CellFrame.Data x M X) (i m : ℕ) (hm : 4 < m + 4)
    (hHigh : ⌊(1 + M.edge (i + 1)) ^ 4⌋₊ < m + 4) :
    let A := x.F.energy.bounded (fun e => if e ∈ cellEvent c M i then (e : ℂ) else 0)
    let C := compress d V F i
    ‖(A * C - C * A) * CellFrame.numberAt x (m + 4)‖ ≤
      2 * c.mass * Real.exp (-(m : ℝ)^2) := by
  intro A C
  let N := CellFrame.numberAt x (m + 4)
  let R := V.Rlarge i m
  have hA : Commute A N := cellEnergy_commutes_number x M i (m + 4)
  have hC : C * N = (1 - R) * N := upper_compress_high_number d V F i m hm hHigh
  have hN : ‖N‖ ≤ 1 := by
    apply projection_norm_le_one
    refine ⟨x.F.number.symm _ (measurableSet_singleton _), ?_⟩
    change x.F.number.P {((m + 4 : ℕ) : ℝ)} * x.F.number.P {((m + 4 : ℕ) : ℝ)} = _
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
    rfl
  have hRight : C * (A * N) = (1 - R) * (A * N) := by
    rw [hA.eq, ← mul_assoc, hC, mul_assoc]
  have hCore : A * (1 - R) - (1 - R) * A = -(A * R - R * A) := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    abel
  have hEq : (A * C - C * A) * N = -(A * R - R * A) * N := by
    rw [sub_mul, mul_assoc A C N, hC, mul_assoc C A N, hRight, ← mul_assoc, ← mul_assoc,
      ← sub_mul, hCore]
  rw [hEq]
  calc
    _ ≤ ‖-(A * R - R * A)‖ * ‖N‖ := norm_mul_le _ _
    _ ≤ ‖A * R - R * A‖ := by
      rw [norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _) hN
    _ ≤ _ := Fields.rareReturn_upper_largeReserve_energy_commutator V i m

end QG.Scalar.Scattering
