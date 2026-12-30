import QG.Scalar.Scattering.Products.FieldPhaseSplit
import QG.Scalar.Scattering.Transport.FieldRadialAction
import QG.Scalar.Fields.Transfers.MovingHardSpectatorOrbit

/-! The positive singleton partition gives the original free phase on the labelled modes. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering
open private fieldBlocks_sum_card from QG.Scalar.Scattering.Products.FieldPhaseSplit

set_option autoImplicit false

/-- One positive block per leg makes the signed spatial energy the free energy. -/
theorem groupSingleton_energy (c : Constants) {k : ℕ} {π : SignedPhasePartition k}
    (hp : FieldBlocks k π) (z : Shell k) :
    signedPhaseEnergy c π z = (freeTotal c.hbar z).1 := by
  classical
  have hPos (a : Finset (Fin k) × Bool) (ha : a ∈ π) : 1 ≤ a.1.card :=
    Finset.card_pos.mpr (hp.1.1 a ha)
  have hCard (a : Finset (Fin k) × Bool) (ha : a ∈ π) : a.1.card = 1 := by
    refine le_antisymm ?_ (hPos a ha)
    by_contra! h
    have hSum : (∑ b ∈ π, (1 : ℕ)) < ∑ b ∈ π, b.1.card :=
      Finset.sum_lt_sum hPos ⟨a, ha, h⟩
    simp [hp.2.2, fieldBlocks_sum_card hp] at hSum
  let single : Fin k ↪ Finset (Fin k) × Bool :=
    ⟨fun i => ({i}, false), fun _ _ h => Finset.singleton_inj.mp (congrArg Prod.fst h)⟩
  have hπ : π = Finset.univ.map single := by
    apply Finset.eq_of_subset_of_card_le _ (by simp [hp.2.2])
    intro a ha
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hCard a ha)
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, Prod.ext hi.symm (hp.2.1 a ha).symm⟩
  rw [signedPhaseEnergy, hπ, Finset.sum_map, freeTotal_time]
  apply Finset.sum_congr rfl
  intro i _
  change (if false then (-1 : ℝ) else 1) * ‖∑ j ∈ ({i} : Finset (Fin k)), c.hbar • z j‖ =
    c.hbar * ‖z i‖
  simp only [Bool.false_eq_true, ite_false, one_mul, Finset.sum_singleton, norm_smul,
    Real.norm_of_nonneg c.quantum.le]

/-- The singleton field packet is the original signed free multiplier on the mode measure. -/
theorem groupSingleton_packet (c : Constants) {k : ℕ} {π : SignedPhasePartition k}
    (hp : FieldBlocks k π) (t : ℝ) (u : Lp ℂ 2 (dm k)) :
    fieldPacketPhase (dm k) c measurable_fst π t u = hardSpectatorOriginalFree c k t u := by
  apply Lp.ext
  filter_upwards [fieldPacketPhase_ae (dm k) c measurable_fst π t u,
    hardSpectatorOriginalFree_ae c k t u] with z hPhase hFree
  rw [hPhase, hFree, signedPhaseFactor, groupSingleton_energy c hp, neg_mul, div_mul_eq_mul_div]


end QG.Scalar.Integration.RegisteredSplitting
