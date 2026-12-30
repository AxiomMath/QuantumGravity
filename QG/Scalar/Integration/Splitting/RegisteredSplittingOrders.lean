import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberColour
import QG.Scalar.Integration.Placement.RelativeOrders

/-! Number and energy at every shifted order for the actual ordered
local splitting, including its reverse time product. The live count
is exactly the floor used for the canonical shell. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders
open private splitting_stagePrice_bound splitting_timeOne_inverse from
  QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N : ℕ} {c : Constants} {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (T : Scheduled W j₀ w) (hd : 25 ≤ w.d) (C : WickVertexCubeFamily N)
    {H : Hilbert} (S : Sectors H) {Z : Unitary H H}
    (hZ : w.Rotation C (ramp c) (profile c) S Z)

include T in
theorem Scheduled.cap_bound (n : ℕ) :
    w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ := (T.cap n).le

private theorem product {A : Spectrum H} {p : ℝ} {V : Fin 2 → ℝ → Unitary H H}
    (he : Z = (V 0 1).trans (V 1 1)) (hi : ∀ i, (V i 1).symm = V i (-1))
    (h : ∀ i t, t ∈ Icc (-1 : ℝ) 1 → PowerOrderOn A (V i t) univ p p) :
    PowerOrderOn A Z univ p p ∧ PowerOrderOn A Z.symm univ p p := by
  rw [he, LinearIsometryEquiv.symm_trans, hi, hi]
  exact ⟨powerOrder_trans (h 0 1 (by norm_num)) (h 1 1 (by norm_num)),
    powerOrder_trans (h 1 (-1) (by norm_num)) (h 0 (-1) (by norm_num))⟩

include T hd hZ in
theorem energy {p : ℝ} (hp : 0 ≤ p) :
    PowerOrderOn (S.fock c.hbar).energy Z univ p p ∧
      PowerOrderOn (S.fock c.hbar).energy Z.symm univ p p := by
  obtain ⟨V, hV, hi, h⟩ := rareReturn_splittingWindow_scaledFlows C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w hd T.cap_bound S Z hZ
  obtain ⟨K, hK, hFlow⟩ := h p hp
  refine product hV hi ?_
  intro i t ht
  have h₁ := hFlow (L := 1) le_rfl i
  rw [one_mul] at h₁
  exact ⟨K, hK.le, fun _ _ _ h => h₁ t ht h⟩

include T hd in
private theorem stage :
    ∃ B > (0 : ℝ), ∀ n, (wickVertexDyadicStageLength (w.J n))^121 *
      Real.sqrt ((w.cap n : ℝ)+1) / ((2:ℝ)^(w.d+n)) ≤ B := by
  obtain ⟨B, hB, h⟩ := splitting_stagePrice_bound 121
  refine ⟨B, hB, fun n => ?_⟩
  let r := (2:ℝ)^(w.d+n)
  have hr : 2 ≤ r := by
    simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ w.d+n)
  have hj := (w.stage n).1
  have hl : 0 ≤ wickVertexDyadicStageLength (w.J n) := by
    have hlog := Real.log_nonneg (show 1 ≤ w.J n by linarith)
    unfold wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith)]
  have hc := Nat.cast_le (α := ℝ).mpr (T.cap_bound n)
  push_cast at hc
  have hcap : (w.cap n : ℝ) ≤ 2*r^2*(w.J n)^(-1/8 : ℝ) := by
    refine hc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (wickVertexDyadic_capStageBound hr hj (w.stage n).2 hcap)
    (pow_nonneg hl _)).trans (h _ hj)

include T hd hZ in
theorem number {p : ℝ} (hp : 0 ≤ p) :
    PowerOrderOn (S.fock c.hbar).number Z univ p p ∧
      PowerOrderOn (S.fock c.hbar).number Z.symm univ p p := by
  obtain ⟨q, hq⟩ := exists_nat_ge p
  obtain ⟨K, _, ht⟩ := wickVertexDyadic_physicalColour_numberGraph C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 q
  let r (n : ℕ) := (2:ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  have hl (n : ℕ) : 1 ≤ ℓ n := by
    have hlog := Real.log_nonneg (show 1 ≤ w.J n by linarith [(w.stage n).1])
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith)]
  have h₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hD (j : ℕ) : 0 ≤ D j := by dsimp [D]; positivity
  obtain ⟨B, hB, hBound⟩ := stage T hd
  obtain ⟨U, V, Y, hU, hV, hY, he⟩ := hZ
  refine product he (fun i => splitting_timeOne_inverse C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w hd S i (U i) (V i) (Y i)
      (hU i) (hV i) (hY i)) ?_
  intro i t _
  refine ⟨Real.exp (K*B*|t|), Real.exp_nonneg _, ?_⟩
  intro u _ y h
  exact ht S w.d ℓ w.I w.cap w.F D hD i (fun n => w.C₁ / r n)
    (fun n => w.C₂ / (r n)^2) hB.le hl w.meets w.bounded hBound (U i) (hU i)
    (V i) (Y i) (hV i) (hY i) hp hq t h

end QG.Scalar.Integration.RegisteredSplitting
