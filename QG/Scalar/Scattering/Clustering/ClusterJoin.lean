import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave

/-! Countwise Fock multiplication and its realization by the finite ordered join. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private orderedCount_wave_same orderedCount_wave_other
  from QG.Scalar.Scattering.Products.OrderedPower
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin

variable {H : Hilbert} (S : Sectors H)

private theorem clusterJoin_split_wave (u v : H.E) {i j n : ℕ} (h : i+j = n) :
    S.wave n ((orderedSplit S i j).adjoint (orderedPure u v)) =ᵐ[volume]
      fun k a =>
        (Real.sqrt ((n.factorial : ℝ) / ((i.factorial : ℝ) * j.factorial)) •
          symmetrize (addSlot (S.wave i u) (S.wave j v)))
          (k ∘ Fin.cast h) (a ∘ Fin.cast h) := by
  subst n
  have hNat := Nat.add_choose_mul_factorial_mul_factorial j i
  rw [Nat.add_comm j i, mul_right_comm _ j.factorial i.factorial] at hNat
  have hReal : (((i+j).choose i : ℕ) : ℝ) * ((i.factorial : ℝ) * j.factorial) =
      ((i+j).factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast hNat
  have hDen : (i.factorial : ℝ) * j.factorial ≠ 0 := by positivity
  have hCoeff := (eq_div_iff hDen).mpr hReal
  rw [← hCoeff]
  exact orderedSplit_adjoint_wave S i j u v

private theorem clusterJoin_sum_wave (ħ : ℝ) (u v : H.E) (n : ℕ) :
    S.wave n (∑ i ∈ Finset.range (n+1),
      (orderedSplit S i (n-i)).adjoint (orderedPure u v)) =ᵐ[volume]
      sectorSum (S.fock ħ) u v n := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fields.wave_sum S Finset.univ _ n).trans ?_
  have hWave (i : Fin (n+1)) := clusterJoin_split_wave S u v
    (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
  filter_upwards [ae_all_iff.mpr hWave] with k hk
  simp only [sectorSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hk i

/-- The wave definition of binary Fock multiplication is equivalent to the
convolution of the adjoint ordered splits at each occupation. -/
theorem multiplies_iff_orderedCount (ħ : ℝ) (u v z : H.E) :
    Multiplies (S.fock ħ) u v z ↔
      ∀ n, orderedCount S n z =
        ∑ i ∈ Finset.range (n+1), (orderedSplit S i (n-i)).adjoint (orderedPure u v) := by
  let T (n i : ℕ) := (orderedSplit S i (n-i)).adjoint (orderedPure u v)
  constructor
  · intro h n
    change orderedCount S n z = ∑ i ∈ Finset.range (n+1), T n i
    apply S.ext
    intro m
    by_cases hm : m = n
    · subst m
      exact (orderedCount_wave_same S n z).trans
        ((h n).trans (clusterJoin_sum_wave S ħ u v n).symm)
    · have hFixed : orderedCount S n (∑ i ∈ Finset.range (n+1), T n i) =
          ∑ i ∈ Finset.range (n+1), T n i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hTerm := orderedSplit_adjoint_count S i (n-i) (orderedPure u v)
        rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at hTerm
        exact hTerm
      rw [← hFixed]
      exact (orderedCount_wave_other S hm z).trans (orderedCount_wave_other S hm _).symm
  · intro h n
    change S.wave n z =ᵐ[volume] sectorSum (S.fock ħ) u v n
    exact (orderedCount_wave_same S n z).symm.trans (by
      rw [h n]
      exact clusterJoin_sum_wave S ħ u v n)

private theorem clusterJoin_split_count (n i j : ℕ) (t : OrderedTensor H.E H.E) :
    orderedCount S n ((orderedSplit S i j).adjoint t) =
      if n = i+j then (orderedSplit S i j).adjoint t else 0 := by
  calc
    _ = orderedCount S n (orderedCount S (i+j) ((orderedSplit S i j).adjoint t)) :=
      congrArg (orderedCount S n) (orderedSplit_adjoint_count S i j t).symm
    _ = _ := by rw [orderedCount_count, orderedSplit_adjoint_count]

private theorem clusterJoin_count_of_le {n r s : ℕ} (hr : n ≤ r) (hs : n ≤ s)
    (t : OrderedTensor H.E H.E) :
    orderedCount S n (fieldJoin S r s t) =
      ∑ i ∈ Finset.range (n+1), (orderedSplit S i (n-i)).adjoint t := by
  classical
  simp only [fieldJoin, sum_apply, map_sum, clusterJoin_split_count]
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (s+1),
        if n = i+j then (orderedSplit S i j).adjoint t else 0 := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) ?_
      intro i _ hi
      have hin : n < i := by
        rw [Finset.mem_range] at hi
        omega
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Finset.sum_eq_single_of_mem (n-i) (Finset.mem_range.mpr (by omega))]
      · exact ite_eq_left (Nat.add_sub_of_le hin).symm
      · intro j _ hj
        exact ite_eq_right (by omega)

/-- The finite ordered join realizes binary Fock multiplication on vectors
with the indicated occupation bounds. -/
theorem fieldJoin_multiplies (ħ : ℝ) {r s : ℕ} {u v : H.E}
    (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) :
    Multiplies (S.fock ħ) u v (fieldJoin S r s (orderedPure u v)) := by
  rw [multiplies_iff_orderedCount S ħ]
  intro n
  rw [fieldJoin_eq_of_low S hu hv
    (orderedLow_mono S (le_max_left r n) hu) (orderedLow_mono S (le_max_left s n) hv)]
  exact clusterJoin_count_of_le S (le_max_right r n) (le_max_right s n) _

end QG.Scalar.Scattering
