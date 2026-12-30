import QG.Scalar.Scattering.PairComparison.PairShiftProject
import QG.Scalar.Scattering.PhaseSpace.Invariance

/-! Tensor count and emitted radius for the canonical hard shift. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private spinTensorCount spinTensorCount_append spinTensorCount_perm
  from QG.Scalar.Scattering.PairComparison.PairShiftProject

private theorem fastShift_spinEntry_species (c : Constants) (k : Shell 3) (e l : Fin 2)
    (z : HardShift.Sample) {s a : Component}
    (h : HardShift.spinEntry c k e l z.1 z.2 s a ≠ 0) : s = sc ↔ a = sc := by
  rcases s with ⟨i, j⟩ | ⟨⟩ <;> rcases a with ⟨r, v⟩ | ⟨⟩ <;>
    simp [HardShift.spinEntry, sc] at h ⊢

private theorem fastShift_sample_mask {c : Constants} {n : ℕ} (b : Spins n) (t : ℕ)
    (u : Sector 2) (k : Shell 3) (e : Fin 2) (a : Spins 2) (z : HardShift.Sample) :
    HardShift.sample c k e a
        (fun p s => if spinTensorCount (Fin.append s b) = t then u p s else 0) z =
      if spinTensorCount (Fin.append a b) = t then HardShift.sample c k e a u z else 0 := by
  let w (s : Spins 2) : ℂ :=
    ((∏ l : Fin 2, HardShift.spinEntry c k e l z.1 z.2 (s l) (a l) : ℝ) : ℂ)
  have hterm (s : Spins 2) (p : Shell 2) :
      w s * (if spinTensorCount (Fin.append s b) = t then u p s else 0) =
        if spinTensorCount (Fin.append a b) = t then w s * u p s else 0 := by
    by_cases hs : ∀ l, s l = sc ↔ a l = sc
    · have hcount : spinTensorCount s = spinTensorCount a := by
        unfold spinTensorCount
        exact Finset.sum_congr rfl (fun l _ => by simp only [hs l])
      simp only [spinTensorCount_append, hcount, mul_ite, mul_zero]
    · obtain ⟨l, hl⟩ := not_forall.mp hs
      have hz : HardShift.spinEntry c k e l z.1 z.2 (s l) (a l) = 0 := by
        by_contra hn
        exact hl (fastShift_spinEntry_species c k e l z hn)
      have hw : w s = 0 := by
        dsimp only [w]
        rw [Finset.prod_eq_zero (Finset.mem_univ l) hz, Complex.ofReal_zero]
      simp only [hw, zero_mul, ite_self]
  dsimp only [w] at hterm
  simp only [HardShift.sample, hterm]
  split_ifs <;> simp

private theorem fastShift_marked_mask {c : Constants} {B : ℝ} (d : HardShift.Data c B)
    {n : ℕ} (b : Spins n) (t : ℕ) (u : Sector 2) (k : Shell 3) (j : Spins 3) :
    HardShift.marked d
        (fun p i => if spinTensorCount (Fin.append i b) = t then u p i else 0) k j =
      if spinTensorCount (Fin.append j b) = t+1 then HardShift.marked d u k j else 0 := by
  by_cases hsc : j 2 = sc
  · have hz (v : Sector 2) : HardShift.marked d v k j = 0 := by
      simp [HardShift.marked, hsc, HardShift.soft, sc]
    simp only [hz, ite_self]
  · let a : Spins 2 := fun l => j l.castSucc
    have hcount : spinTensorCount j = spinTensorCount a + 1 := by
      conv_lhs => rw [spinTensorCount, Fin.sum_univ_castSucc]
      change (∑ l : Fin 2, if a l = sc then 0 else 1) + (if j 2 = sc then 0 else 1) = _
      simp only [hsc, ite_false, spinTensorCount]
    have hmatch : spinTensorCount (Fin.append j b) = t+1 ↔
        spinTensorCount (Fin.append a b) = t := by
      rw [spinTensorCount_append, spinTensorCount_append, hcount]
      omega
    simp only [HardShift.marked, fastShift_sample_mask, hmatch, a]
    split_ifs <;> simp

/-- A count mask on an active pair becomes the next count mask after the hard
shift. The spectator spins carry the same count on both sides. -/
theorem fastShift_raise_mask {c : Constants} {B : ℝ} (d : HardShift.Data c B)
    {n : ℕ} (b : Spins n) (t : ℕ) (u : Sector 2) (k : Shell 3) (j : Spins 3) :
    HardShift.raise d (fun p i => if spinTensorCount (Fin.append i b) = t then u p i else 0)
        k j =
      if spinTensorCount (Fin.append j b) = t+1 then HardShift.raise d u k j else 0 := by
  have hc (σ : Equiv.Perm (Fin 3)) :
      spinTensorCount (Fin.append (j ∘ σ) b) = spinTensorCount (Fin.append j b) := by
    simp only [spinTensorCount_append, spinTensorCount_perm]
  simp only [HardShift.raise, symmetrize, fastShift_marked_mask, hc]
  split_ifs <;> simp

/-- Every nonzero symmetrized coefficient has a tensor leg within the
upper radius allowed by the marked window. -/
theorem fastShift_raise_soft {c : Constants} {B : ℝ} (d : HardShift.Data c B)
    (u : Sector 2) (k : Shell 3) (j : Spins 3) (h : HardShift.raise d u k j ≠ 0) :
    ∃ l, j l ≠ sc ∧ ‖k l‖ ≤ (total k).1 * ((total k).1 / c.mass)^4 := by
  have hmarked : ∃ σ : Equiv.Perm (Fin 3), HardShift.marked d u (k ∘ σ) (j ∘ σ) ≠ 0 := by
    by_contra! hz
    exact h (by simp only [HardShift.raise, symmetrize, hz, Finset.sum_const_zero, zero_div,
      mul_zero])
  obtain ⟨σ, hσ⟩ := hmarked
  obtain ⟨hShell, hOuter, hSpin⟩ := HardShift.marked_support d u _ _ hσ
  have hEnergy : 0 < (total (k ∘ σ)).1 := by
    unfold total
    rw [Prod.fst_sum]
    exact Finset.sum_pos (fun i _ => norm_pos_iff.mpr (hShell.1.1 i)) Finset.univ_nonempty
  have hUpper : ‖(k ∘ σ) 2‖ / (total (k ∘ σ)).1 ≤ ((total (k ∘ σ)).1 / c.mass)^4 :=
    hOuter.2.2.2
  have hRadius := (div_le_iff₀ hEnergy).mp hUpper
  exact ⟨σ 2, hSpin, by
    simpa only [total_perm, Function.comp_apply] using hRadius.trans_eq (mul_comm _ _)⟩

end QG.Scalar.Scattering
