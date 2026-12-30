import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Fields.Operators.Infrared

/-! Ordinary amplitude validity along marked canonical histories. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel (Amp Amplitude Chart Constants History Label Mark Space3 amplitude energyData prefixAt
  SmoothEnergy toAmp toEnergy waitTime weightedAmp xNorm)
open Canonical Boson

/-- The energy data of a label recovers its ordinary amplitude almost everywhere. -/
theorem energy_toAmp_ae (c : Constants) (z : Label) :
    toAmp c (energyData c z) =ᵐ[volume] amplitude c.hbar z := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hn : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))
  simp only [energyData, toAmp, toEnergy, weightedAmp, smul_smul,
    inv_mul_cancel₀ hn.ne', one_smul]

/-- Energy data of a label is valid after conversion to an ordinary amplitude. -/
theorem energy_toAmp (c : Constants) (z : Label) : Amplitude (toAmp c (energyData c z)) := by
  have h := energy_toAmp_ae c z
  have ha := amplitude_valid c.quantum z
  refine ⟨fun i => (ha.1 i).ae_eq (h.symm.mono fun k hk => congrFun hk i), ?_⟩
  filter_upwards [h, ha.2] with k he hk
  rwa [he]

private theorem toAmp_zero (c : Constants) : toAmp c 0 = 0 := by
  funext k
  simp [toAmp, weightedAmp]

private theorem toAmp_add (c : Constants) (y z : Amp) :
    toAmp c (y + z) = toAmp c y + toAmp c z := by
  funext k
  simp [toAmp, weightedAmp, smul_add]

variable {c : Constants} {C : Chart c} (e : Evolution C)

/-- Validity propagates from the preceding wait and the new label at each restart. -/
theorem restart_toAmp {d : History} (hd : Regular e d) {i : ℕ} (hi : i < d.length) :
    Amplitude (toAmp c (restart e d i)) := by
  induction i with
  | zero =>
      simpa [restart, follow, ScalarModel.toAmp, weightedAmp] using
        energy_toAmp c (d[0]?.getD (0, 0)).1
  | succ i ih =>
      have hlt : i < d.length := Nat.lt_of_succ_lt hi
      obtain ⟨hy, δ, hδ, hsize, htime⟩ := regular_restart e hd hlt
      have hprev := flow_toAmp e hy hsize hδ (ih hlt) htime
      have htake : d.take (i + 1) = prefixAt d i 1 := by
        have hdrop : (d.drop i).take 1 = [d[i]] := by
          rw [List.drop_eq_getElem_cons hlt]
          rfl
        rw [List.take_succ_eq_append_getElem hlt, prefixAt, hdrop]
        simp
      have hprefix : Amplitude (toAmp c (follow e (d.take (i + 1)))) := by
        rw [htake, follow_prefixAt e hlt, one_mul]
        exact hprev
      rw [restart, toAmp_add]
      exact amplitude_add hprefix (energy_toAmp c _)

/-- Every mark of a good history has a valid ordinary amplitude, including both wait faces. -/
theorem mark_toAmp {D : Set History} (hD : GoodFamily e D) {d k : History}
    (hd : d ∈ D) (hk : Mark d k) : Amplitude (toAmp c (follow e k)) := by
  have hreg := regular_of_goodFamily e hD hd
  rcases hk with rfl | ⟨i, hi, s, hs, rfl⟩
  · change Amplitude (toAmp c 0)
    rw [toAmp_zero]
    exact zero_amplitude
  · obtain ⟨hy, δ, hδ, hsize, htime⟩ := regular_restart e hreg hi
    have ht : |s * waitTime d i| ≤ e.time / δ := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans htime
    rw [follow_prefixAt e hi s]
    exact flow_toAmp e hy hsize hδ (restart_toAmp e hreg hi) ht

end QG.Scalar.Fields
