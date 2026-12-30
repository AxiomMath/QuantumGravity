import QG.Scalar.Integration.Propagation.RegisteredShiftExtract
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardRetained

/-! The original scalar vacancies satisfy the old retained-row test and
are extracted in full at the separating threshold. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH
open Canonical.BindingRanges (scalarLegs shape)
open Fields (ResponseRetainedRow SpinShellObservable responseOldHardTest responseRetainedTest)
open QG.Scalar.Dynamics.Radiation (impulseHardThreshold)

set_option autoImplicit false

/-- Every leg of the scalar vacancy belongs to the old hard group.
The prescribed patch test then places it in the old retained row. -/
theorem scalar_retained {c : Constants} {C R₀ : ℝ}
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (i : ResponseRetainedRow) (hi : i.1 ≠ 2) (hr : R₀ ≤ r i.2.1) (hC : 1 ≤ C)
    (hlo : (2 : ℝ)^i.2.2 / C ≤ r i.2.1 ^ (5/3 : ℝ))
    (hhi : r i.2.1 ^ (5/3 : ℝ) ≤ C * (2 : ℝ)^i.2.2)
    {n : ℕ} (hn : n = 5 ∨ n = 6) {k : Shell n} {σ : Spins n}
    (hd : Body.energy c k ∈ Icc ((2 : ℝ)^i.2.2 / C) (C * (2 : ℝ)^i.2.2))
    (hs : scalarLegs c k σ) (hp : patch.value k σ i) :
    responseRetainedTest c C R₀ patch i k σ := by
  have hDyad : 0 < (2 : ℝ)^i.2.2 := zpow_pos (by norm_num) _
  have hE : 0 < Body.energy c k := (div_pos hDyad (zero_lt_one.trans_le hC)).trans_le hd.1
  have hHard : responseOldHardTest c C ((2 : ℝ)^i.2.2) k σ := by
    refine ⟨Finset.univ, ?_, ?_, ?_⟩
    · simpa only [Finset.card_univ, Fintype.card_fin] using hn
    · intro a _
      change σ a = sc ∧ frequency c (k a) ∈
        Ioo ((1/10 : ℝ) * Body.energy c k) ((6/25 : ℝ) * Body.energy c k)
      exact ⟨(hs a).1, (lt_div_iff₀ hE).mp (hs a).2.1,
        (div_lt_iff₀ hE).mp ((hs a).2.2.trans_eq (by norm_num))⟩
    · change Body.energy c k - Body.energy c k ≤ C * ((2 : ℝ)^i.2.2) ^ (2/5 : ℝ)
      rw [sub_self]
      exact mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hDyad.le _)
  simp only [responseRetainedTest, hi, ite_false]
  refine ⟨hr, hlo, hhi, hd, ?_, Or.inr ⟨hHard, hp⟩⟩
  rintro ⟨a, ha, _, _⟩
  exact ha (hs a).1

/-- At the separating threshold the identity embedding extracts the entire
scalar vacancy, keeping its energy and its original shape. -/
theorem scalar_extract {c : Constants} {n : ℕ} {C d : ℝ} {k : Shell n} {σ : Spins n}
    (hC : 1 ≤ C) (hd : 0 < d) (hD : d / C ≤ Body.energy c k)
    (hs : scalarLegs c k σ) {S : Set (Shell n)} (h : shape k ∈ S) :
    extract c (impulseHardThreshold C d) S k := by
  have hScale : 0 < d / C := div_pos hd (zero_lt_one.trans_le hC)
  have hE : 0 < Body.energy c k := hScale.trans_le hD
  have hThreshold : impulseHardThreshold C d = (d / C) / 40 := by
    rw [impulseHardThreshold, div_div, mul_comm C]
  have hLeg : impulseHardThreshold C d < (1/10 : ℝ) * Body.energy c k := by
    rw [hThreshold]
    linarith only [hScale, hD]
  refine ⟨Function.Embedding.refl (Fin n), ?_, ?_, h⟩
  · intro a
    exact ⟨fun _ => ⟨a, rfl⟩, fun _ => hLeg.trans ((lt_div_iff₀ hE).mp (hs a).2.1)⟩
  · change 10 * impulseHardThreshold C d < Body.energy c k
    rw [hThreshold]
    linarith only [hScale, hD]

end QG.Scalar.Integration.RegisteredShift
