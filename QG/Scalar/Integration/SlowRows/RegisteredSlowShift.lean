import QG.Scalar.Integration.LocalTests.RegisteredColourVisible

/-! The slow shell norm bound from three-step propagation in the count. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition
open private norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false

private theorem count_inner_zero (N : Spectrum completedHilbert) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    {u v : completedHilbert.E} (hu : N.P A u = u) (hv : N.P B v = v) :
    ⟪u, v⟫_ℂ = 0 := by
  have hz : N.P A v = 0 := calc
    _ = (N.P A * N.P B) v := congrArg (N.P A) hv.symm
    _ = 0 := by
      rw [← N.inter _ _ hA hB, Set.disjoint_iff_inter_eq_empty.mp hAB]
      exact (lawZero N MeasurableSet.empty v).mp measure_empty
  calc
    _ = ⟪N.P A u, v⟫_ℂ := by rw [hu]
    _ = 0 := by
      rw [← (N.P A).adjoint_inner_right, (N.symm _ hA).adjoint_eq, hz, inner_zero_right]

private theorem separated_count_windows {i j : ℕ} (hij : i + 7 ≤ j) :
    Disjoint (Set.Icc ((i : ℝ) - 3) (i + 3)) (Set.Icc ((j : ℝ) - 3) (j + 3)) := by
  have h : (i : ℝ) + 7 ≤ j := by exact_mod_cast hij
  exact Set.disjoint_left.mpr fun _ hi hj => by linarith only [hi.2, hj.1, h]

/-- A local count-slice bound costs at most seven after summing the count slices. -/
theorem slow_shift_bound (N : Spectrum completedHilbert) (K : Op completedHilbert)
    {n : ℕ} {x : completedHilbert.E}
    (hx : (∑ m ∈ Finset.range (n + 1), N.P {(m : ℝ)} x) = x)
    {b : ℝ} (hb : 0 ≤ b)
    (hprice : ∀ m : ℕ, m ≤ n → ‖K (N.P {(m : ℝ)} x)‖ ≤ b * ‖N.P {(m : ℝ)} x‖)
    (hshift : ∀ m : ℕ, m ≤ n →
      N.P (Set.Icc ((m : ℝ) - 3) (m + 3)) (K (N.P {(m : ℝ)} x)) = K (N.P {(m : ℝ)} x)) :
    ‖K x‖ ≤ 7 * b * ‖x‖ := by
  let I := Finset.range (n + 1)
  let G (q : ℕ) := I.filter (fun m => m % 7 = q)
  let v (m : ℕ) := N.P {(m : ℝ)} x
  let z (m : ℕ) := K (v m)
  have hv (m : ℕ) : N.P {(m : ℝ)} (v m) = v m := by
    change (N.P {(m : ℝ)} * N.P {(m : ℝ)}) x = _
    rw [← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), Set.inter_self]
  have hInputOrth : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have hd : Disjoint ({(i : ℝ)} : Set ℝ) {(j : ℝ)} := by
      apply Set.disjoint_left.mpr
      intro t hi hj
      have h : (i : ℝ) = (j : ℝ) :=
        (Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)
      exact hij (by exact_mod_cast h)
    exact count_inner_zero N (measurableSet_singleton _) (measurableSet_singleton _) hd
      (hv i) (hv j)
  have hInputSq : (∑ m ∈ I, ‖v m‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [← norm_sum_sq v I hInputOrth]
    exact congrArg (fun y : completedHilbert.E => ‖y‖ ^ 2) hx
  have hIndex {q m : ℕ} (hm : m ∈ G q) : m ≤ n :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  have hOutputSq (q : ℕ) : ‖∑ m ∈ G q, z m‖ ^ 2 = ∑ m ∈ G q, ‖z m‖ ^ 2 := by
    have hOrth : Pairwise fun i j : {m // m ∈ G q} => ⟪z i, z j⟫_ℂ = 0 := by
      intro i j hij
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
      have he : (i : ℕ) % 7 = (j : ℕ) % 7 :=
        (Finset.mem_filter.mp i.2).2.trans (Finset.mem_filter.mp j.2).2.symm
      have hd : Disjoint (Set.Icc (((i : ℕ) : ℝ) - 3) (i + 3))
          (Set.Icc (((j : ℕ) : ℝ) - 3) (j + 3)) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact separated_count_windows (by omega)
        · exact (separated_count_windows (by omega)).symm
      exact count_inner_zero N measurableSet_Icc measurableSet_Icc hd
        (hshift i (hIndex i.2)) (hshift j (hIndex j.2))
    rw [← Finset.sum_attach (G q) z, ← Finset.sum_attach (G q) (fun m => ‖z m‖ ^ 2)]
    exact norm_sum_sq (fun i : {m // m ∈ G q} => z i) (G q).attach hOrth
  have hClass (q : ℕ) : ‖∑ m ∈ G q, z m‖ ≤ b * ‖x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
    rw [hOutputSq]
    calc
      _ ≤ ∑ m ∈ G q, (b * ‖v m‖) ^ 2 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hprice m (hIndex hm)) 2
      _ = b ^ 2 * ∑ m ∈ G q, ‖v m‖ ^ 2 := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ b ^ 2 * ∑ m ∈ I, ‖v m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)
      _ = _ := by rw [hInputSq, mul_pow]
  have hTag (m : ℕ) (_ : m ∈ I) : m % 7 ∈ Finset.range 7 :=
    Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  calc
    _ = ‖K (∑ m ∈ I, v m)‖ := congrArg (fun y : completedHilbert.E => ‖K y‖) hx.symm
    _ = ‖∑ m ∈ I, z m‖ := by rw [map_sum K]
    _ = ‖∑ q ∈ Finset.range 7, ∑ m ∈ G q, z m‖ := by
      rw [show (∑ q ∈ Finset.range 7, ∑ m ∈ G q, z m) = ∑ m ∈ I, z m from
        Finset.sum_fiberwise_of_maps_to hTag z]
    _ ≤ ∑ q ∈ Finset.range 7, ‖∑ m ∈ G q, z m‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.range 7, b * ‖x‖ := Finset.sum_le_sum fun q _ => hClass q
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]


end QG.Scalar.Integration.RegisteredSplitting
