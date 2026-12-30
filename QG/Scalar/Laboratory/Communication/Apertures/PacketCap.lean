import QG.Scalar.Laboratory.Controls.LabPacketEnergy
import QG.Scalar.Laboratory.Dials.LabCapTail

/-! Finite packet families fit inside one sharp upper energy cutoff. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Measurements.Laboratory.PacketCap

open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c}

/-- A vector fixed at one upper cut is fixed at every larger cut. -/
theorem energyCutoff_mono {v : x.H.E} {d D : ℝ} (hd : d ≤ D)
    (hv : x.F.energy.P (Iic d) v = v) : x.F.energy.P (Iic D) v = v := by
  have he : x.F.energy.P (Iic D) * x.F.energy.P (Iic d) = x.F.energy.P (Iic d) := by
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr hd)]
  calc
    _ = x.F.energy.P (Iic D) (x.F.energy.P (Iic d) v) := by rw [hv]
    _ = _ := by rw [← mul_apply_eq_comp, he, hv]

/-- Compact supports of the finitely many occupied sectors yield a
nonnegative threshold for all larger upper cuts. -/
theorem finitePacket_fixed_above {v : x.H.E} (hv : finitePacket x v) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d ≥ D, x.F.energy.P (Iic d) v = v := by
  obtain ⟨D, hD, hFix⟩ := QG.Scalar.Laboratory.labFinitePacket_energyCutoff x hv
  exact ⟨D, hD, fun _ hd => energyCutoff_mono hd hFix⟩

/-- One threshold works for a finite family of genuine packets. -/
theorem finitePacket_family_fixed_above {I : Type*} [Finite I] (v : I → x.H.E)
    (hv : ∀ i, finitePacket x (v i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d ≥ D, ∀ i, x.F.energy.P (Iic d) (v i) = v i := by
  choose R _ hR using fun i => finitePacket_fixed_above (hv i)
  obtain ⟨D, hD⟩ := (finite_range R).bddAbove
  exact ⟨max 0 D, le_max_left _ _, fun d hd i =>
    hR i d ((hD (mem_range_self i)).trans ((le_max_right _ _).trans hd))⟩

end QG.Scalar.Measurements.Laboratory.PacketCap
