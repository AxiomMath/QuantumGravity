import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Scattering.Shifts.HardShiftNull

/-! Scalar sign, complex conjugation and the spatial character of the hard shift. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.HardShift
open QG.Scalar.Binding.RowSign (weight)

private theorem sample_sign (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) (z : Sample) :
    sample c k i a (onSector .sign c u) z = weight a * sample c k i a u z := by
  unfold sample
  split_ifs
  · simp only [onSector]
    rw [mul_left_comm (weight a)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h :
        (∏ j : Fin 2, (Canonical.HardShift.spinEntry c k i j z.1 z.2 (s j) (a j) : ℂ)) * weight s =
        (∏ j : Fin 2, (Canonical.HardShift.spinEntry c k i j z.1 z.2 (s j) (a j) : ℂ)) * weight a := by
      unfold weight
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases s j with ⟨r,t⟩ | ⟨⟩ <;> rcases a j with ⟨f,g⟩ | ⟨⟩ <;>
        simp [Canonical.HardShift.spinEntry, sc]
    rw [Complex.ofReal_prod, ← mul_assoc, h]
    ring
  · simp

private theorem marked_sign (d : Data c B) (u : Sector 2) (k : Shell 3) (a : Spins 3) :
    Canonical.HardShift.marked d (onSector .sign c u) k a = weight a * Canonical.HardShift.marked d u k a := by
  unfold Canonical.HardShift.marked
  split_ifs
  · by_cases ha : a 2 = sc
    · simp [ha, soft, sc]
    · have hw : weight a = weight (fun j : Fin 2 => a j.castSucc) := by
        simp [weight, Fin.prod_univ_castSucc, ha]
      simp only [sample_sign, integral_const_mul, hw]
      rw [mul_left_comm (weight _)]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm (soft k i (a 2) : ℂ) _ _
  · simp

theorem raise_sign (d : Data c B) (u : Sector 2) :
    Canonical.HardShift.raise d (onSector .sign c u) = onSector .sign c (Canonical.HardShift.raise d u) := by
  funext k a
  have hw (σ : Equiv.Perm (Fin 3)) : weight (a ∘ σ) = weight a :=
    Equiv.prod_comp σ (fun i => if a i = sc then (-1 : ℂ) else 1)
  change Canonical.HardShift.raise d (onSector .sign c u) k a =
    weight a * Canonical.HardShift.raise d u k a
  simp only [Canonical.HardShift.raise, symmetrize, marked_sign, hw, ← Finset.mul_sum]
  rw [mul_left_comm (weight a), mul_div_assoc]

private theorem sample_conj (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) (z : Sample) :
    sample c k i a (fun p b => conj (u p b)) z = conj (sample c k i a u z) := by
  unfold sample
  split_ifs <;> simp only [map_zero, map_mul, map_sum, Complex.conj_ofReal]

theorem shiftSample_conj (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) :
    sample c k i a (fun p b => conj (u p b)) = fun z => conj (sample c k i a u z) :=
  funext (sample_conj c k i a u)

theorem raise_conj_eq (d : Data c B) (u : Sector 2) :
    Canonical.HardShift.raise d (fun p b => conj (u p b)) = fun k a => conj (Canonical.HardShift.raise d u k a) := by
  have h (k : Shell 3) (a : Spins 3) :
      Canonical.HardShift.marked d (fun p b => conj (u p b)) k a = conj (Canonical.HardShift.marked d u k a) := by
    unfold Canonical.HardShift.marked
    split_ifs <;>
      simp only [map_zero, map_mul, map_sum, Complex.conj_ofReal, shiftSample_conj, integral_conj]
  funext k a
  simp only [Canonical.HardShift.raise, symmetrize, h, map_div₀, map_mul, map_sum, Complex.conj_ofReal, map_natCast]

private theorem character_time (c : Constants) (y : Space3) (P Q : Four) (h : P.2 = Q.2) :
    character c.hbar (0,y) P = character c.hbar (0,y) Q := by simp [character, h]

private theorem sample_spatial (c : Constants) (y : Space3) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) (z : Sample) :
    sample c k i a (onSector (.spatial y) c u) z =
      character c.hbar (0,y) (total k) * sample c k i a u z := by
  unfold sample
  split_ifs with hi
  · have hP := hardShift_incoming_total c k i z.1 z.2 hi.2
    have hχ : character c.hbar (0,y) (total (incoming c k i z.1 z.2)) =
        character c.hbar (0,y) (total k) := by
      rw [hP]
      exact character_time c y _ _ rfl
    simp only [onSector, hχ]
    rw [mul_left_comm (character c.hbar (0,y) (total k))]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm (_ : ℂ) _ _
  · simp

private theorem marked_spatial (d : Data c B) (y : Space3) (u : Sector 2)
    (k : Shell 3) (a : Spins 3) :
    Canonical.HardShift.marked d (onSector (.spatial y) c u) k a =
      character c.hbar (0,y) (total k) * Canonical.HardShift.marked d u k a := by
  unfold Canonical.HardShift.marked
  split_ifs
  · simp only [sample_spatial, integral_const_mul]
    rw [mul_left_comm (character c.hbar (0,y) (total k))]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (soft k i (a 2) : ℂ) _ _
  · simp

theorem raise_spatial (d : Data c B) (y : Space3) (u : Sector 2) :
    Canonical.HardShift.raise d (onSector (.spatial y) c u) = onSector (.spatial y) c (Canonical.HardShift.raise d u) := by
  funext k a
  have h (σ : Equiv.Perm (Fin 3)) : total (k ∘ σ) = total k :=
    Equiv.sum_comp σ (fun i => nullVec (k i))
  change Canonical.HardShift.raise d (onSector (.spatial y) c u) k a =
    character c.hbar (0,y) (total k) * Canonical.HardShift.raise d u k a
  simp only [Canonical.HardShift.raise, symmetrize, marked_spatial, h, ← Finset.mul_sum]
  rw [mul_left_comm (character c.hbar (0,y) (total k)), mul_div_assoc]

end QG.Scalar.Scattering.RadialMotion
