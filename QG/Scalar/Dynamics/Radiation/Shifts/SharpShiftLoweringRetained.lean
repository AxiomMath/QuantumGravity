import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLowering
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesisRetained

/-! Exact shifted square prices on the disjoint retained rows. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "obs" => responseRetainedObservable c C R₀ patch
local notation "σ" => SpinShellObservable.spectral obs S
local notation "event" => responseRetainedEvent R order
local notation "row" => responseRetainedVector S C R₀ patch R order
set_option quotPrecheck false in
local notation "ρ" => fun i : ResponseRetainedRow => r i.2.1
set_option quotPrecheck false in
local notation "dyad" => fun i : ResponseRetainedRow => (2 : ℝ) ^ i.2.2

private theorem retained_lowering_old_price (v : x.H.E) (i : ResponseRetainedRow)
    (hi : i.1 ≠ 2) (hv : row v i ≠ 0) :
    dyad i / C ≤ (ρ i) ^ (5 / 3 : ℝ) ∧ (ρ i) ^ (5 / 3 : ℝ) ≤ C * dyad i := by
  by_contra hp
  apply hv
  apply ((obs).event_zero_iff S (responseRetainedEvent_measurable R order i) v).mpr
  intro n
  exact Filter.Eventually.of_forall fun k j hj => by
    have h := (responseRetainedEvent_test R order i hj).2
    change responseRetainedTest c C R₀ patch i k j at h
    simp only [responseRetainedTest, hi, ite_false] at h
    exact (hp ⟨h.2.1, h.2.2.1⟩).elim

private theorem retained_lowering_old_ratio {D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    {i k : ResponseRetainedRow}
    (hi : dyad i / C ≤ (ρ i) ^ (5 / 3 : ℝ))
    (hk : (ρ k) ^ (5 / 3 : ℝ) ≤ C * dyad k) (h : dyad k ≤ D * dyad i) :
    ρ k ≤ (C^2 * D) ^ (3 / 5 : ℝ) * ρ i := by
  have hri : 0 ≤ ρ i := by unfold r; positivity
  have hrk : 0 ≤ ρ k := by unfold r; positivity
  have hM : 0 ≤ C^2 * D := mul_nonneg (sq_nonneg _) hD
  have hPower : (ρ k) ^ (5 / 3 : ℝ) ≤ (C^2 * D) * (ρ i) ^ (5 / 3 : ℝ) := by
    have hi' := (div_le_iff₀ hC).mp hi
    calc
      _ ≤ C * dyad k := hk
      _ ≤ C * (D * dyad i) := mul_le_mul_of_nonneg_left h hC.le
      _ ≤ C * (D * ((ρ i) ^ (5 / 3 : ℝ) * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi' hD) hC.le
      _ = _ := by ring
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg hrk _) hPower
    (by norm_num : (0 : ℝ) ≤ 3 / 5)
  rw [Real.mul_rpow hM (Real.rpow_nonneg hri _), ← Real.rpow_mul hri,
    ← Real.rpow_mul hrk, show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one] at hRoot
  exact hRoot

variable {ι κ : Type*}

/-- Retained transitions compare the exact square prices on the sum of the
selected input dyads. The branch, old dyad, and carrying comparisons are
conditions on nonzero blocks of the contraction. -/
theorem sharp_shift_lowering_retained [Countable ι]
    (inRow : ι ↪ ResponseRetainedRow) (outRow : κ ↪ ResponseRetainedRow)
    (U : Op x.H) (hU : ∀ y, ‖U y‖ ≤ ‖y‖) {D s q : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hBranch : ∀ i k v, (inRow i).1 ≠ (outRow k).1 →
      row (U (row v (inRow i))) (outRow k) = 0)
    (hDyad : ∀ i k v, (inRow i).1 ≠ 2 → (outRow k).1 ≠ 2 →
      D * dyad (inRow i) < dyad (outRow k) → row (U (row v (inRow i))) (outRow k) = 0)
    (hCarry : ∀ i k v, (inRow i).1 = 2 → (outRow k).1 = 2 →
      C^4 * ρ (inRow i) < ρ (outRow k) → row (U (row v (inRow i))) (outRow k) = 0)
    (v : x.H.E) (hPrice : Summable (fun i => ((ρ (inRow i) + s)^q)^2 * ‖row v (inRow i)‖^2)) :
    let z := ∑' i, row v (inRow i)
    let M := max ((C^2*D) ^ (3 / 5 : ℝ)) (C^4)
    let g := fun k => ((ρ (outRow k) + s)^q)^2 * ‖row (U z) (outRow k)‖^2
    Summable g ∧ (∑' k, g k) ≤
      (M^q)^2 * ∑' i, ((ρ (inRow i) + s)^q)^2 * ‖row v (inRow i)‖^2 := by
  intro z M g
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let P (i : ResponseRetainedRow) := (σ).P (event i)
  have hMeas := responseRetainedEvent_measurable R order
  have hSelf (i : ResponseRetainedRow) : IsSelfAdjoint (P i) := (σ).symm _ (hMeas i)
  have hIdem (i : ResponseRetainedRow) : P i * P i = P i := by
    rw [← (σ).inter _ _ (hMeas i) (hMeas i), inter_self]
  have hApart (i k : ResponseRetainedRow) (hik : i ≠ k) : P i * P k = 0 := by
    rw [← (σ).inter _ _ (hMeas i) (hMeas k),
      disjoint_iff_inter_eq_empty.mp (responseRetainedEvent_apart R order hik)]
    ext y
    exact (lawZero σ MeasurableSet.empty y).mp measure_empty
  have hz : HasSum (fun i => P (inRow i) v) z :=
    (spectral_hasSum σ (fun i => event (inRow i)) (fun i => hMeas (inRow i))
      (fun _ _ hij => responseRetainedEvent_apart R order (inRow.injective.ne hij)) v).summable.hasSum
  have hpos (i : ResponseRetainedRow) : 0 ≤ ρ i + s := add_nonneg (by unfold r; positivity) hs
  have hM : 1 ≤ M := (one_le_pow₀ hC).trans (le_max_right _ _)
  have hTransfer (i : ι) (k : κ)
      (h : M^q * (ρ (inRow i) + s)^q < (ρ (outRow k) + s)^q) (y : x.H.E) :
      row (U (row y (inRow i))) (outRow k) = 0 := by
    by_contra hn
    have hb : (inRow i).1 = (outRow k).1 := by
      by_contra hh
      exact hn (hBranch i k y hh)
    have hRatio : ρ (outRow k) ≤ M * ρ (inRow i) := by
      by_cases hi : (inRow i).1 = 2
      · have hj : (outRow k).1 = 2 := hb.symm.trans hi
        have hc : ρ (outRow k) ≤ C^4 * ρ (inRow i) := le_of_not_gt
          (fun hh => hn (hCarry i k y hi hj hh))
        exact hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold r; positivity))
      · have hj : (outRow k).1 ≠ 2 := fun hh => hi (hb.trans hh)
        have hIn : row y (inRow i) ≠ 0 := fun hh => hn (by
          rw [hh, map_zero]
          exact map_zero (P (outRow k)))
        have hiP := (retained_lowering_old_price S C R₀ patch R order y (inRow i) hi hIn).1
        have hjP := (retained_lowering_old_price S C R₀ patch R order
          (U (row y (inRow i))) (outRow k) hj hn).2
        have hd : dyad (outRow k) ≤ D * dyad (inRow i) := le_of_not_gt
          (fun hh => hn (hDyad i k y hi hj hh))
        exact (retained_lowering_old_ratio (C := C) hC₀ (zero_le_one.trans hD) hiP hjP hd).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold r; positivity))
    have hShift : ρ (outRow k) + s ≤ M * (ρ (inRow i) + s) := by
      rw [mul_add]
      exact add_le_add hRatio (le_mul_of_one_le_left hs hM)
    have hMono := Real.rpow_le_rpow (hpos (outRow k)) hShift hq
    rw [Real.mul_rpow (zero_le_one.trans hM) (hpos (inRow i))] at hMono
    exact (not_lt_of_ge hMono) h
  exact sharp_shift_lowering_hasSum (P ∘ inRow) (P ∘ outRow) U hU
    (fun i => hSelf (inRow i)) (fun i j hij => hApart _ _ (inRow.injective.ne hij))
    (fun k => hSelf (outRow k)) (fun k => hIdem (outRow k))
    (fun k l hkl => hApart _ _ (outRow.injective.ne hkl))
    (fun i => (ρ (inRow i)+s)^q) (fun k => (ρ (outRow k)+s)^q) (M^q)
    (fun k => Real.rpow_nonneg (hpos (outRow k)) _) hTransfer hz hPrice

/-- After summing the ordinary dyads at each carrying price, a spin
projection and the lowering isometry preserve the established square bound. -/
theorem sharp_shift_lowering_carry_aggregate
    (v : x.H.E) {s q : ℝ} (P : ℕ → Op x.H) (hP : ∀ j, ‖P j‖ ≤ 1)
    (V : ℕ → Unitary x.H x.H)
    (hPrice : Summable (fun jd : ℕ × ℤ => ((r jd.1 + s)^q)^2 * ‖row v (2, jd.1, jd.2)‖^2)) :
    let g := fun j => ((r j+s)^q)^2 * ‖V j (P j (∑' d : ℤ, row v (2,j,d)))‖^2
    Summable g ∧
      (∑' j, g j) ≤ ∑' jd : ℕ × ℤ, ((r jd.1 + s)^q)^2 * ‖row v (2, jd.1, jd.2)‖^2 := by
  intro g
  have hBound (J : Finset ℕ) : (∑ j ∈ J, g j) ≤
      ∑' jd : ℕ × ℤ, ((r jd.1 + s)^q)^2 * ‖row v (2, jd.1, jd.2)‖^2 := by
    have h := responseCarrying_aggregate_before_lowering S C R₀ patch R order
      v J P hP V (fun j => (r j+s)^q)
    refine h.trans ?_
    simp_rw [← tsum_mul_left]
    rw [hPrice.tsum_prod]
    exact hPrice.prod.sum_le_tsum J fun j _ =>
      tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSum : Summable g := summable_of_sum_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hBound
  exact ⟨hSum, hSum.tsum_le_of_sum_le hBound⟩

end QG.Scalar.Dynamics.Radiation
