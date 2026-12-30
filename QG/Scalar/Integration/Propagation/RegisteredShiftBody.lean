import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
import QG.Canonical.BlackHoles.BodyPlacement
import QG.Scalar.Scattering.Transport.FieldCutSpan

/-! Bounds on the energy outside the filling band and on TT frequencies
throughout the closed canonical body rows. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Canonical.BodyPlacement (Supported)

namespace QG.Scalar.Integration.RegisteredShift

open Scattering (fieldCut_span_support)
open private section_energy_additive rowFrequency_nonneg from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

private theorem section_body {c : Constants} {x : Realized c}
    {b : Radius} (p : Body.Calibration b) {m n : ℕ} (hm : 1024 ≤ m)
    {copy hard : Bool} {U : Set ℝ} {g : Space3 → Sector n}
    {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (hw : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) :
    let A := scale m
    Body.energy c w - Body.bandSum c w (Body.filling A) ≤ 20 * A ^ (17/16 : ℝ) ∧
      ∀ i, σ i ≠ sc → frequency c (w i) ≤ 1 := by
  let A := scale m
  have hm₁ : 1 ≤ m := by omega
  have hm' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hA : 1 < A := one_lt_pow₀ hm' (by decide : (4 : ℕ) ≠ 0)
  change Body.energy c w - Body.bandSum c w (Body.filling A) ≤ 20 * A ^ (17/16 : ℝ) ∧
    ∀ i, σ i ≠ sc → frequency c (w i) ≤ 1
  constructor
  · obtain ⟨π, hr, _, _, hEnergy⟩ := section_energy_additive p hm₁ hA hw
    let k := w ∘ π ∘ Fin.castAdd 3
    have hBudget : QG.Scalar.Binding.rowBudget c A hard k ≤ A ^ (17/16 : ℝ) +
        Body.bandSum c k (Body.filling A) := by
      obtain ⟨_, _, _, _, _, _, hPaid⟩ := hr
      cases hard
      · simp only [Bool.false_eq_true, ↓reduceIte] at hPaid
        exact add_le_add hPaid.2.2 le_rfl
      · exact le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hA.le) _)
    have hFilling : Body.bandSum c k (Body.filling A) ≤ Body.bandSum c w (Body.filling A) := by
      let f (i : Fin (n + 3)) :=
        if frequency c (w i) ∈ Body.filling A then frequency c (w i) else 0
      change (∑ i : Fin n, f (π (Fin.castAdd 3 i))) ≤ ∑ i, f i
      rw [← Equiv.sum_comp π f, Fin.sum_univ_add]
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro i _
      dsimp only [f]
      split_ifs
      · exact rowFrequency_nonneg c _
      · exact le_rfl
    have hPower : A ≤ A ^ (17/16 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA.le
        (by norm_num : (1 : ℝ) ≤ 17/16)
    change Body.energy c w ≤ QG.Scalar.Binding.rowBudget c A hard k + 17 * A at hEnergy
    linarith only [hEnergy, hBudget, hFilling, hPower, hA]
  · obtain ⟨τ, hMarker, hr, _⟩ := QG.Scalar.Binding.MarkerRows.sectionWave_witness p hw
    have hLeg : ∀ i : Fin (n + 3), σ (τ i) ≠ sc → frequency c (w (τ i)) ≤ 1 := by
      refine Fin.addCases (fun j hSpin => ?_) (fun j hSpin => (hSpin (hMarker j).1).elim)
      rcases hr.2.2.2.2.1 j with hLow | hFill | ⟨hScalar, _⟩
      · exact hLow.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hA.le (by norm_num))
      · exact hFill.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hA.le (by norm_num))
      · exact (hSpin hScalar).elim
    intro i
    simpa only [Equiv.apply_symm_apply] using hLeg (τ.symm i)

/-- The energy outside the filling band and each TT frequency are bounded
on the closed row span for either copy and any price set. -/
theorem row_body {c : Constants} (x : Realized c) {b : Radius} (p : Body.Calibration b)
    {m : ℕ} (hm : 1024 ≤ m) {copy : Bool} {U : Set ℝ} {v : x.H.E}
    (hv : v ∈ rowSpan x p m copy U) :
    let A := scale m
    Supported x v (fun _ k σ =>
      Body.energy c k - Body.bandSum c k (Body.filling A) ≤ 20 * A ^ (17/16 : ℝ) ∧
      ∀ i, σ i ≠ sc → frequency c (k i) ≤ 1) := by
  intro A n
  refine ae_all_iff.mpr fun σ => fieldCut_span_support (x := x) σ _ ?_ hv
  rintro u ⟨l, g, hard, hOff, hWave⟩
  by_cases hn : n = l + 3
  · subst n
    filter_upwards [hWave] with k hk hne
    rw [hk] at hne
    exact section_body p hm hne
  · filter_upwards [hOff n hn] with k hk hne
    exact (hne (congrFun hk σ)).elim

end QG.Scalar.Integration.RegisteredShift
