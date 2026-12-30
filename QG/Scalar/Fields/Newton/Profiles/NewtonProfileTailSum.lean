import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTailShell

/-! Uniform operator norm control of the omitted large-radius colour shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice
open private poleDyad_log_le poleDyad_summable from QG.Scalar.Scattering.Products.PoleDyadTail

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The masked window sum at input occupation `⌈L^4⌉₊` is approximated
in operator norm by its retained shells through radius `L^32`.
The same finite set works for all nonnegative energy ceilings. -/
theorem newton_profile_tail_sum {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ L : ℝ in atTop, ∀ (w : SplittingWindows N c) {U : ℝ → ℕ → Op completedHilbert},
      NewtonColourWindows C R ρ w U →
      ∀ {B : ℕ → Op completedHilbert}, (∀ i, NewtonColourMask c (B i)) →
      ∀ (keep : ℕ → Prop) [DecidablePred keep], ∃ s : Finset ℕ,
        (∀ i, i ∈ s ↔ keep i ∧ r (w.d + i) ≤ L^32) ∧
        ∀ {D : ℝ}, 0 ≤ D →
          let n : ℕ := ⌈L^4⌉₊
          let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
          ∀ {T : Op completedHilbert}, NewtonColourWindowSum w U B keep D n T →
            ‖T - ∑ i ∈ s, B i * w.datedShell completedSectors (U D) i * B i * Q‖ ≤
              (L^8)⁻¹ := by
  obtain ⟨K, hK, hShellPrice⟩ := newton_profile_tail_shell C c R hρ hρ₀ hρ₁
  let q : ℝ := (2 : ℝ)^(-1/8 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let p (k : ℕ) : ℝ := (4 + (k : ℝ))^120 * q^k
  have hp : Summable p := poleDyad_summable 120 hq hq₁
  let budget : ℝ := K * (4 : ℝ)^4 * ∑' k : ℕ, p k
  have hBudget := (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).eventually_ge_atTop budget
  filter_upwards [eventually_ge_atTop (1 : ℝ), hBudget] with L hL hBudget
  intro w U hU B hB keep _
  have hrTop : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hrTop.eventually_gt_atTop (L^32))
  let s := (Finset.range M).filter fun i => keep i ∧ r (w.d + i) ≤ L^32
  have hMem (i : ℕ) : i ∈ s ↔ keep i ∧ r (w.d + i) ≤ L^32 := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
    exact lt_of_not_ge fun h => (not_lt_of_ge hi.2) (hM (w.d + i) (by omega))
  refine ⟨s, hMem, ?_⟩
  intro D hD n Q T hT
  let ℓ (i : ℕ) := wickVertexDyadicStageLength (w.J i)
  have hℓ (i : ℕ) : 1 ≤ ℓ i ∧ ℓ i ≤ 3 + Real.log (1 + r (w.d + i)) :=
    colour_length (w.stage i).1 (w.stage i).2
  have hr (i : ℕ) : 0 < r (w.d + i) := pow_pos (by norm_num) _
  let row (i : ℕ) : Op completedHilbert :=
    B i * w.datedShell completedSectors (U D) i * B i * Q
  have hRow (i : ℕ) : ‖row i‖ ≤ K * ((n : ℝ) + 2)^4 * ℓ i ^ 120 / r (w.d + i) := by
    have hNonneg : 0 ≤ K * ((n : ℝ) + 2)^4 * ℓ i ^ 120 / r (w.d + i) :=
      div_nonneg (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (hℓ i).1) _)) (hr i).le
    apply ContinuousLinearMap.opNorm_le_bound _ hNonneg
    intro u
    have hFix : finiteCount (base c) n (Q u) := by
      let E : Spectrum completedHilbert := (base c).F.number
      change (E.P (Iic (n : ℝ)) * E.P (Iic (n : ℝ))) u = E.P (Iic (n : ℝ)) u
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hCount : B i (Q u) ∈ orderedLow completedSectors n :=
      (field_count_iff (x := base c) (n := n) completedSectors rfl (v := B i (Q u))).mpr
        ((hB i).count hFix)
    calc
      ‖row i u‖ ≤ ‖w.datedShell completedSectors (U D) i (B i (Q u))‖ := (hB i).contract _
      _ ≤ K * ((n : ℝ) + 2)^4 * ℓ i ^ 120 / r (w.d + i) * ‖B i (Q u)‖ :=
        hShellPrice n (hr i) (hℓ i).1 (w.I i) (w.meets i) (w.covers i) completedSectors hD
          (w.cap i) (w.F i) (w.bounded i) (w.cutoff i) (U D i) (hU D hD i)
          (w.C₁ / r (w.d + i)) (w.C₂ / r (w.d + i)^2) (B i (Q u)) hCount
      _ ≤ _ := mul_le_mul_of_nonneg_left (((hB i).contract (Q u)).trans
        ((fromSpectral (base c).F.number).contract measurableSet_Iic u)) hNonneg
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hCountBound : (n : ℝ) + 2 ≤ 4 * L^4 := by
    have hCeil : (n : ℝ) < L^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hCeil, one_le_pow₀ hL (n := 4)]
  let coeff : ℝ := K * (4 : ℝ)^4 * (L^12)⁻¹
  let majorant (k : ℕ) := coeff * p k
  have hMajorant₀ (k : ℕ) : 0 ≤ majorant k := by dsimp [majorant, coeff, p]; positivity
  have hMajorant : Summable majorant := hp.mul_left coeff
  have hFar (i : ℕ) (hi : L^32 < r (w.d + i)) : ‖row i‖ ≤ majorant (w.d + i) := by
    let radius := r (w.d + i)
    have hPower : (L^32)^(7/8 : ℝ) = L^28 := by
      rw [← Real.rpow_natCast L 32, ← Real.rpow_mul hLpos.le,
        show (↑(32 : ℕ) : ℝ) * (7/8) = ↑(28 : ℕ) by norm_num, Real.rpow_natCast]
    have hRadius : L^28 ≤ radius^(7/8 : ℝ) :=
      hPower ▸ Real.rpow_le_rpow (by positivity) hi.le (by norm_num : (0 : ℝ) ≤ 7/8)
    have hRatio : radius^(7/8 : ℝ) / radius = q^(w.d + i) := by
      rw [← Real.rpow_sub_one (hr i).ne', show (7/8 : ℝ) - 1 = -1/8 by norm_num]
      dsimp only [radius, r, q]
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    have hLog : ℓ i ^ 120 ≤ (4 + ((w.d + i : ℕ) : ℝ))^120 :=
      pow_le_pow_left₀ (zero_le_one.trans (hℓ i).1)
        ((hℓ i).2.trans (poleDyad_log_le (w.d + i))) 120
    have hℓ₀ : 0 ≤ ℓ i := zero_le_one.trans (hℓ i).1
    calc
      ‖row i‖ ≤ K * ((n : ℝ) + 2)^4 * ℓ i ^ 120 / radius := hRow i
      _ ≤ K * (4 * L^4)^4 * ℓ i ^ 120 / radius :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hCountBound 4) hK)
            (pow_nonneg hℓ₀ _)) (hr i).le
      _ = coeff * (L^28 * (ℓ i ^ 120 / radius)) := by
        dsimp only [coeff]
        field_simp [hLpos.ne']
      _ ≤ coeff * (radius^(7/8 : ℝ) * (ℓ i ^ 120 / radius)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRadius
          (div_nonneg (pow_nonneg hℓ₀ _) (hr i).le)) (by dsimp [coeff]; positivity)
      _ = coeff * (ℓ i ^ 120 * q^(w.d + i)) := by rw [← hRatio]; ring
      _ ≤ majorant (w.d + i) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hLog (pow_nonneg hq.le _)) (by dsimp [coeff]; positivity)
  let head (i : ℕ) := if i ∈ s then row i else 0
  let tail (i : ℕ) := (if keep i then row i else 0) - head i
  have hHead : HasSum head (∑ i ∈ s, row i) := by
    have hHeadSum : HasSum head (∑ i ∈ s, head i) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right hi)
    have hHeadOn : (∑ i ∈ s, head i) = ∑ i ∈ s, row i :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    rwa [hHeadOn] at hHeadSum
  have hTail : HasSum tail (T - ∑ i ∈ s, row i) :=
    (show HasSum (fun i => if keep i then row i else 0) T from hT).sub hHead
  have hDom (i : ℕ) : ‖tail i‖ ≤ majorant (w.d + i) := by
    by_cases hi : i ∈ s
    · simpa only [tail, head, ite_eq_left hi, ite_eq_left ((hMem i).mp hi).1, sub_self, norm_zero]
        using hMajorant₀ (w.d + i)
    · by_cases hKeep : keep i
      · have hRadius : L^32 < r (w.d + i) :=
          lt_of_not_ge fun h => hi ((hMem i).mpr ⟨hKeep, h⟩)
        simpa only [tail, head, ite_eq_right hi, ite_eq_left hKeep, sub_zero] using hFar i hRadius
      · simpa only [tail, head, ite_eq_right hi, ite_eq_right hKeep, sub_zero, norm_zero] using
          hMajorant₀ (w.d + i)
  have hInjective : Function.Injective (w.d + · : ℕ → ℕ) := fun _ _ => Nat.add_left_cancel
  have hNormTail : Summable fun i => ‖tail i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom (hMajorant.comp_injective hInjective)
  change ‖T - ∑ i ∈ s, row i‖ ≤ _
  rw [← hTail.tsum_eq]
  calc
    _ ≤ ∑' i : ℕ, ‖tail i‖ := norm_tsum_le_tsum_norm hNormTail
    _ ≤ ∑' k : ℕ, majorant k :=
      hNormTail.tsum_le_tsum_of_inj _ hInjective (fun k _ => hMajorant₀ k) hDom hMajorant
    _ = (L^12)⁻¹ * budget := by
      simp only [majorant, tsum_mul_left, coeff, budget]
      ring
    _ ≤ (L^12)⁻¹ * L^4 := mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = _ := by field_simp

end QG.Scalar.Fields
