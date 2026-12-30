import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces

/-! Multiplier enclosures on raw row tests, independent of their enumeration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation
namespace ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private candidate retained_union from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage
open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private maxTT_common_frequency maxTT_mono tt_retained_old_test tt_retained_carrier_test
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private returnRowPrice returnRowPrice_ge returnRow_energy
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy
open private leakage_row_test from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakageRows

variable {c : Constants} (R : ShiftRows c)

/-- The two-sided row radius bounds refer only to raw tests. -/
def Window (R : ShiftRows c) (B : ℝ) (j n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  let D := (freeTotal c.hbar k).1
  r j ≤ B*(1+D) ∧ ((R.low n k σ ∧ D ≤ B*r j) ∨
    ∃ i, (R.top < (freeTotal c.hbar k).1 ∧ responseRetainedTest c R.C R.R₀ R.patch i k σ) ∧
      r j ≤ B*r i.2.1 ∧ r i.2.1 ≤ B*r j)

def WindowsOn (R : ShiftRows c) (X : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ B ≥ (1:ℝ), ∃ F : ℕ → Op completedHilbert,
    (∀ v w, HasSum (fun j => ⟪F j v,w⟫_ℂ) ⟪X v - v,w⟫_ℂ) ∧
    (∀ j v, Supported (base c) v (fun n k σ => ¬ R.Window B j n k σ) → F j v = 0) ∧
    (∀ j v, Supported (base c) (F j v) (R.Window B j))

theorem selected_of_test {i : ResponseRetainedRow} {n : ℕ} {k : Shell n} {σ : Spins n}
    (hTop : R.top < (freeTotal c.hbar k).1)
    (ht : responseRetainedTest c R.C R.R₀ R.patch i k σ) : ∃ j, R.Selected j k σ := by
  apply Set.mem_iUnion.mp
  change (responseRetainedObservable c R.C R.R₀ R.patch).value k σ ∈
    ⋃ j, responseRetainedEvent R.top R.order j
  rw [retained_union]
  exact Set.mem_iUnion.mpr ⟨i, ⟨hTop, ht⟩⟩

/-- A single constant compares the radii of any simultaneous retained tests. -/
theorem test_radius_overlap : ∃ M ≥ (1:ℝ), ∀ {n : ℕ} {k : Shell n} {σ : Spins n}
    {i j : ResponseRetainedRow},
    responseRetainedTest c R.C R.R₀ R.patch i k σ →
    responseRetainedTest c R.C R.R₀ R.patch j k σ →
    r i.2.1 ≤ M*r j.2.1 ∧ r j.2.1 ≤ M*r i.2.1 := by
  let C := R.C
  let H := C*returnRowPrice C
  have hC : 1 ≤ C := R.hC
  have hCpos := zero_lt_one.trans_le hC
  have hH : 1 ≤ H :=
    one_le_mul_of_one_le_of_one_le hC (hC.trans (returnRowPrice_ge hC))
  have hH₀ := zero_le_one.trans hH
  obtain ⟨a, ha⟩ := eventually_atTop.mp (impulse_ttWindow_old_gap hC (zero_lt_one.trans_le hH))
  let U := max 1 a
  let Mmix := C*(H*U)
  have hU : 1 ≤ U := le_max_left _ _
  have hHU : 1 ≤ H*U := one_le_mul_of_one_le_of_one_le hH hU
  have hMmix : 1 ≤ Mmix := one_le_mul_of_one_le_of_one_le hC hHU
  let G := C*H*C^(5/3:ℝ)
  let Mold := G^(3/5:ℝ)
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hH) (Real.one_le_rpow hC (by norm_num))
  let M := max (C^4) (max Mold Mmix)
  have hmCarry : C^4 ≤ M := le_max_left _ _
  have hmOld : Mold ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hmMix : Mmix ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 1 ≤ M := hMmix.trans hmMix
  refine ⟨M, hM, ?_⟩
  intro n k σ i j htI htJ
  let dyad (i : ResponseRetainedRow) : ℝ := 2^i.2.2
  have hDyad₀ (i : ResponseRetainedRow) : 0 ≤ dyad i := by dsimp [dyad]; positivity
  have hRadius₁ (i : ResponseRetainedRow) : 1 ≤ r i.2.1 :=
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hRadius₀ (i : ResponseRetainedRow) : 0 ≤ r i.2.1 := zero_le_one.trans (hRadius₁ i)
  have hDyad {l q : ResponseRetainedRow}
      (hl : responseRetainedTest c C R.R₀ R.patch l k σ)
      (hq : responseRetainedTest c C R.R₀ R.patch q k σ) : dyad l ≤ H*dyad q := by
    calc
      _ ≤ Body.energy c k * C := (div_le_iff₀ hCpos).mp (returnRow_energy hC R.hR hl).1
      _ ≤ (returnRowPrice C*dyad q)*C :=
        mul_le_mul_of_nonneg_right (returnRow_energy hC R.hR hq).2 hCpos.le
      _ = _ := by dsimp only [H]; ring
  have hOld {l q : ResponseRetainedRow} (hlOld : l.1 ≠ 2)
      (hl : responseRetainedTest c C R.R₀ R.patch l k σ)
      (hq : responseRetainedTest c C R.R₀ R.patch q k σ) : r l.2.1 ≤ M*r q.2.1 := by
    have hPower : (r l.2.1)^(5/3:ℝ) ≤ G*(r q.2.1)^(5/3:ℝ) := by
      calc
        _ ≤ C*dyad l := (leakage_row_test hC hl).2.2.1 hlOld
        _ ≤ C*(H*dyad q) := mul_le_mul_of_nonneg_left (hDyad hl hq) hCpos.le
        _ ≤ C*(H*(C^(5/3:ℝ)*(r q.2.1)^(5/3:ℝ))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (leakage_row_test hC hq).2.1 hH₀) hCpos.le
        _ = _ := by dsimp only [G]; ring
    have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (hRadius₀ l) _) hPower
      (by norm_num : (0:ℝ) ≤ 3/5)
    rw [Real.mul_rpow (zero_le_one.trans hG) (Real.rpow_nonneg (hRadius₀ q) _),
      ← Real.rpow_mul (hRadius₀ l), ← Real.rpow_mul (hRadius₀ q),
      show (5/3:ℝ)*(3/5)=1 by norm_num, Real.rpow_one, Real.rpow_one] at hRoot
    exact hRoot.trans (mul_le_mul_of_nonneg_right hmOld (hRadius₀ q))
  have hMix {l q : ResponseRetainedRow} (hlOld : l.1 ≠ 2) (hqCarry : q.1 = 2)
      (hl : responseRetainedTest c C R.R₀ R.patch l k σ)
      (hq : responseRetainedTest c C R.R₀ R.patch q k σ) :
      r l.2.1 ≤ M*r q.2.1 ∧ r q.2.1 ≤ M*r l.2.1 := by
    have hUq : dyad q ≤ U := by
      by_contra h
      have hu : U ≤ dyad q := (lt_of_not_ge h).le
      have hu₁ := hU.trans hu
      have hdu : dyad l ≤ H*(dyad q)^(3/2:ℝ) :=
        (hDyad hl hq).trans (mul_le_mul_of_nonneg_left (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu₁
            (by norm_num : (1:ℝ) ≤ 3/2)) hH₀)
      have hqStrip := tt_retained_carrier_test C R.R₀ R.patch hqCarry hq
      have hqPrice := hq
      simp only [responseRetainedTest, hqCarry, ite_true] at hqPrice
      have hGap := ha (dyad q) ((le_max_right _ _).trans hu) (hDyad₀ l) hdu
        hqPrice.2.1 hqPrice.2.2.1
      have hSub : ttWindow C (r q.2.1) ⊆ Ioi ((dyad l)^(3/20:ℝ)) :=
        fun _ he => hGap.trans_le he.1
      exact tt_retained_old_test C R.R₀ R.patch hlOld hl (maxTT_mono hSub hqStrip)
    have hBound {o : ResponseRetainedRow}
        (ho : responseRetainedTest c C R.R₀ R.patch o k σ)
        (hDom : dyad o ≤ H*U) : r o.2.1 ≤ M :=
      ((leakage_row_test hC ho).1.trans
        (mul_le_mul_of_nonneg_left (max_le hHU hDom) hCpos.le)).trans hmMix
    have hlM := hBound hl ((hDyad hl hq).trans (mul_le_mul_of_nonneg_left hUq hH₀))
    have hqM := hBound hq (hUq.trans (le_mul_of_one_le_left (zero_le_one.trans hU) hH))
    exact ⟨hlM.trans (le_mul_of_one_le_right (zero_le_one.trans hM) (hRadius₁ q)),
      hqM.trans (le_mul_of_one_le_right (zero_le_one.trans hM) (hRadius₁ l))⟩
  by_cases hi : i.1 = 2
  · by_cases hj : j.1 = 2
    · obtain ⟨e, heI, heJ⟩ := maxTT_common_frequency
        (tt_retained_carrier_test C R.R₀ R.patch hi htI)
        (tt_retained_carrier_test C R.R₀ R.patch hj htJ)
      obtain ⟨hIJ, hJI⟩ := impulse_ttWindow_comparable hC
        (R.hR.trans htI.1) (R.hR.trans htJ.1) heI heJ
      exact ⟨hIJ.trans (mul_le_mul_of_nonneg_right hmCarry (hRadius₀ j)),
        hJI.trans (mul_le_mul_of_nonneg_right hmCarry (hRadius₀ i))⟩
    · exact (hMix hj hi htJ htI).symm
  · by_cases hj : j.1 = 2
    · exact hMix hi hj htI htJ
    · exact ⟨hOld hi htI htJ, hOld hj htJ htI⟩

variable {R}

theorem window_face (R : ShiftRows c) {B : ℝ} (hB : 1 ≤ B) :
    ∃ D ≥ (1 : ℝ), ∀ {j n : ℕ} {k : Shell n} {σ : Spins n},
      R.Window B j n k σ → R.Face D j n k σ := by
  obtain ⟨M, hM, hCompare⟩ := R.test_radius_overlap
  have hB₀ := zero_le_one.trans hB
  have hBM : B ≤ B*M := le_mul_of_one_le_right hB₀ hM
  have hFace {j n : ℕ} {k : Shell n} {σ : Spins n} (hWin : R.Window B j n k σ) :
      R.Face (B*M) j n k σ := by
    let D := (freeTotal c.hbar k).1
    have hj₀ : 0 ≤ r j := by unfold r; positivity
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ B*(1+D) := hWin.1
        _ ≤ (B*(1+D))*M := le_mul_of_one_le_right (hj₀.trans hWin.1) hM
        _ = _ := by ring
    · rcases hWin.2 with ⟨hLow, hE⟩ | ⟨i, ⟨hTop, hi⟩, hji, hij⟩
      · exact Or.inl ⟨hLow, hE.trans (mul_le_mul_of_nonneg_right hBM hj₀)⟩
      · obtain ⟨l, hl⟩ := R.selected_of_test hTop hi
        obtain ⟨hil, hli⟩ := hCompare hi (R.selected_test hl).2
        refine Or.inr ⟨l, hl, ?_, ?_⟩
        · exact hji.trans ((mul_le_mul_of_nonneg_left hil hB₀).trans_eq (by ring))
        · exact hli.trans ((mul_le_mul_of_nonneg_left hij (zero_le_one.trans hM)).trans_eq (by ring))
  exact ⟨B*M, one_le_mul_of_one_le_of_one_le hB hM, hFace⟩

theorem WindowsOn.faces {X : Unitary completedHilbert completedHilbert}
    (h : R.WindowsOn X) : R.Faces X := by
  obtain ⟨B, hB, F, hSum, hKill, hRange⟩ := h
  obtain ⟨D, hD, hFace⟩ := R.window_face hB
  refine ⟨D, hD, F, hSum, ?_, ?_⟩
  · intro j v hv
    apply hKill
    intro n
    filter_upwards [hv n] with k hk σ hNZ hWin
    exact hk σ hNZ (hFace hWin)
  · intro j v n
    filter_upwards [hRange j v n] with k hk σ hNZ
    exact hFace (hk σ hNZ)

end ShiftRows
end QG.Scalar.Dynamics.Radiation
