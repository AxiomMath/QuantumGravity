import QG.Scalar.Scattering.UpperClock.Operators.UpperProtected

/-! The physical delay vanishes on every protected upper lane. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay LogMass QG.Scalar.Scattering

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private reserveDataLane reserveDataLane_space reserveDataLane_count from QG.Scalar.Scattering.Reserves.ReserveDataDecay
open private CellReserve.Data.spaceComplete from QG.Canonical.CellReserve

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}

private theorem delayLI_number_zero (x : Realized c) (d : Design c M) (j k : ℕ)
    (hk : k ∉ Finset.Icc 5 ⌊(1+M.edge (j+1))^4⌋₊) :
    LI x d j * CellFrame.numberAt x k = 0 := by
  let N := CellFrame.numberAt x k
  let P := cellProjection x M j
  let J := Finset.Icc 5 ⌊(1+M.edge (j+1))^4⌋₊
  let B₀ (n : ℕ) := B x d.g n (d.D n)
  have hp : Commute P N :=
    energy_number_commute x (cellEvent_measurable c M j) (measurableSet_singleton _)
  have he : (∑ n ∈ J, B₀ n) * N = 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro n hn
    have hnk : (n : ℝ) ∉ ({(k : ℝ)} : Set ℝ) := by
      simpa only [mem_singleton_iff, Nat.cast_inj] using (show n ≠ k from fun h => hk (h ▸ hn))
    change B₀ n * x.F.number.P {(k : ℝ)} = 0
    rw [delayB_number x _ n _ (measurableSet_singleton _), ite_eq_right hnk]
  change P * (∑ n ∈ J, B₀ n) * P * N = 0
  rw [mul_assoc _ P N, hp.eq, mul_assoc, ← mul_assoc (∑ n ∈ J, B₀ n) N P,
    he, zero_mul, mul_zero]

private theorem delayCellEnd_le_coarse {M : UpperMesh} (C : CellReserve.Blocks M) (j : ℕ) :
    M.edge (j+1) ≤ C.d j := by
  apply le_of_not_gt
  intro h
  let z := max (M.edge j) (C.d j)
  have hz : z ∈ M.cell j := ⟨le_max_left _ _,
    max_lt (M.ordered (Nat.lt_succ_self j)) h⟩
  exact (C.cellInBlock j hz).2.not_ge (le_max_right _ _)

private theorem delayCoarse_ge_four {M : UpperMesh} (C : CellReserve.Blocks M)
    (hC : 1 ≤ C.Eres) (j : ℕ) : 4 ≤ C.d j := by
  have h0 : 4 ≤ CellReserve.coarseEdge C.firstPower 0 := by
    have he := C.firstUpper
    change 1 ≤ CellReserve.reserveStart C.a C.trialPower at hC
    linarith
  apply h0.trans
  exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; simp [Nat.cast_nonneg])

private theorem delayLI_large_cut {M : UpperMesh} (C : CellReserve.Blocks M)
    (hC : 1 ≤ C.Eres) (j m : ℕ) (hm : (C.d j)^8 < (m : ℝ)) :
    m+4 ∉ Finset.Icc 5 ⌊(1+M.edge (j+1))^4⌋₊ := by
  intro h
  have hnat := (Finset.mem_Icc.mp h).2
  have hc := delayCoarse_ge_four C hC j
  have he := delayCellEnd_le_coarse C j
  have hz : 0 ≤ 1 + M.edge (j+1) := by
    have hh : M.B ≤ M.edge (j+1) := M.first ▸ M.ordered.monotone (Nat.zero_le _)
    linarith [M.low]
  have hsq : 1 + M.edge (j+1) ≤ C.d j ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ C.d j - 4 by linarith) (show 0 ≤ C.d j by linarith)]
  have hreal := (Nat.le_floor_iff (pow_nonneg hz 4)).mp hnat
  have hpow := pow_le_pow_left₀ hz hsq 4
  rw [← pow_mul] at hpow
  norm_num at hpow
  push_cast at hreal
  linarith

private theorem delayOnly_count (x : Realized c) (k : ℕ) {v : x.H.E}
    (hv : ∀ l ≠ k, x.F.wave l v =ᵐ[volume] 0) : CellFrame.numberAt x k v = v := by
  apply wave_extensionality x.F
  intro l
  by_cases hl : l = k
  · subst l
    filter_upwards [x.F.count _ (measurableSet_singleton (k : ℝ)) k v] with a ha
    rw [CellFrame.numberAt, ha, ite_eq_left (mem_singleton _)]
  · filter_upwards [x.F.count _ (measurableSet_singleton (k : ℝ)) l v, hv l hl] with a ha hb
    rw [CellFrame.numberAt, ha, hb]
    simp only [Pi.zero_apply, ite_self]

private theorem delayLI_reserve_zero (V : CellReserve.Data x M ϑ) (d : Design c M)
    (hC : 1 ≤ V.blocks.Eres) (j : ℕ) : LI x d j * V.R j = 0 := by
  let L := (LI x d j).ker
  have hL : IsClosed (L : Set x.H.E) := (LI x d j).isClosed_ker
  have hspace : V.space j ≤ L := by
    rw [reserveDataLane_space]
    apply Submodule.topologicalClosure_minimal _ _ hL
    apply iSup_le
    intro k v hv
    have hsupport := delayOnly_count x k (reserveDataLane_count V j k hv)
    have hzero (hk : k ∉ Finset.Icc 5 ⌊(1+M.edge (j+1))^4⌋₊) : v ∈ L := by
      change LI x d j v = 0
      rw [← hsupport]
      exact DFunLike.congr_fun (delayLI_number_zero x d j k hk) v
    by_cases hk : k ≤ 4
    · exact hzero fun h => by have hh := (Finset.mem_Icc.mp h).1; omega
    · have hlt : 4 < k := lt_of_not_ge hk
      have hk' : k-4+4 = k := by omega
      have hv' : v ∈ V.largeSpace j (k-4) := by
        simpa only [reserveDataLane, show k ≠ 4 by omega, hlt, ite_false, ite_true] using hv
      rw [CellReserve.Data.largeSpace] at hv'
      split at hv'
      next hm =>
        apply hzero
        rw [← hk']
        exact delayLI_large_cut V.blocks hC j _ hm.2
      next _ =>
        rw [show v = 0 from (Submodule.mem_bot ℂ).mp hv']
        exact L.zero_mem
  apply ContinuousLinearMap.ext
  intro v
  exact hspace ((V.space j).starProjection_apply_mem v)

/-- The actual upper delay annihilates the canonical reserve and both
frame ranges. The reserve floor is achieved by increasing the trial start. -/
theorem delayLI_protected_zero (F : CellFrame.Data x M X)
    (hC : 1 ≤ V.blocks.Eres) (j : ℕ) :
    LI x d j * protectedSpace V F j = 0 := by
  let L := LI x d j
  have ha : L * F.Pa = 0 := by
    have h := delayLI_number_zero x d j 3 (by simp)
    calc
      _ = (L * CellFrame.numberAt x 3) * F.Pa := by rw [mul_assoc, F.activeCount]
      _ = _ := by rw [h, zero_mul]
  have hb : L * F.Pb = 0 := by
    have h := delayLI_number_zero x d j 2 (by simp)
    calc
      _ = (L * CellFrame.numberAt x 2) * F.Pb := by rw [mul_assoc, F.pairCount]
      _ = _ := by rw [h, zero_mul]
  rw [protectedSpace, mul_add, ← mul_assoc, delay_cell_right, mul_add, ha, hb,
    delayLI_reserve_zero V d hC, add_zero, add_zero]

/-- At the prescribed high trial start the exact full upper data require
only the common fitted identification and its physical frame. -/
def upperFullData_of_reserveStart {p : Packets x} {A : CollisionData} (h : FullCollisionCoreBounds p A)
    {d : Design c M} {V : CellReserve.Data h.fullSignedRealization M ϑ}
    (R : Fit d V) (F : CellFrame.Data h.fullSignedRealization M R.X)
    (hC : 1 ≤ V.blocks.Eres) : Data d V :=
  upperFullData h R F (upperCompression_count F) (protectedSpace_projection F)
    (fun j => ⟨(delayLI_bounds h.fullSignedRealization d j).1,
      (delayLI_bounds h.fullSignedRealization d j).2, delayLI_protected_zero F hC j⟩)
    (protectedSpace_decays F)

end QG.Canonical.UpperClock
