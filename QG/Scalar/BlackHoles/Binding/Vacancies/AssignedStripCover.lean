import QG.Canonical.BlackHoles.BindingRanges

/-! Resolution of a fixed compressed block into its assigned unit-price
strips, including the zero blocks below the assignment floor. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges

namespace QG.Scalar.Binding

/-- The half-open assigned strips partition the nonnegative price axis.
A price at an integer is included in the strip starting there. -/
theorem iUnion_stripWindow : (⋃ j : ℕ, stripWindow j) = Ici (0 : ℝ) := by
  ext u
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact (Nat.cast_nonneg j).trans hj.1
  · intro hu
    exact mem_iUnion.mpr ⟨⌊u⌋₊, Nat.floor_le hu, Nat.lt_floor_add_one u⟩

theorem stripWindow_pairwise_disjoint : Pairwise (fun i j : ℕ => Disjoint (stripWindow i) (stripWindow j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_le_of_gt hi.2) (h.trans hj.1)
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
    exact (not_le_of_gt hj.2) (h.trans hi.1)

/-- The full closed spectral window of an admitted fixed block is covered
by the assigned strips. -/
theorem fixedBlock_window_subset_assignedStrips {m : ℕ} (hm : 8 ≤ m) :
    Icc (scale m - 8 * (scale m)^(3/4:ℝ)) (4 * scale m) ⊆ ⋃ j : ℕ, stripWindow j := by
  rw [iUnion_stripWindow]
  have hcast : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (scale m)^(3/4:ℝ) = (m : ℝ)^3 := by
    rw [scale, ← Real.rpow_natCast_mul (Nat.cast_nonneg m) 4]
    norm_num [Real.rpow_natCast]
  have hlo : 0 ≤ scale m - 8 * (scale m)^(3/4:ℝ) := by
    rw [hpow, scale, show (m : ℝ)^4 - 8 * (m : ℝ)^3 = (m - 8) * m^3 by ring]
    exact mul_nonneg (sub_nonneg.mpr hcast) (pow_nonneg (Nat.cast_nonneg m) _)
  exact fun _ hu => hlo.trans hu.1

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

/-- Countable norm summation of every assigned strip to its fixed block.
This directly supplies `Binding.assignedCover`. -/
theorem assignedStripCover (C : Compression M) (hfirst : 8 ≤ M.first) (m : ℕ)
    (v : x.H.E) :
    HasSum (fun j : ℕ => M.compressed.P (stripWindow j) (C.fixed m v)) (C.fixed m v) := by
  by_cases hm : M.first ≤ m
  · let W := Icc (scale m - 8 * (scale m)^(3/4:ℝ)) (4 * scale m)
    let U := ⋃ j : ℕ, stripWindow j
    have hU : MeasurableSet U := MeasurableSet.iUnion (fun _ => measurableSet_Ico)
    have hWU : W ⊆ U := fixedBlock_window_subset_assignedStrips (hfirst.trans hm)
    have hblock : M.compressed.P W * C.fixed m = C.fixed m := C.blockSpectrum m
    have hprod : M.compressed.P U * M.compressed.P W = M.compressed.P W := by
      rw [← M.compressed.inter U W hU measurableSet_Icc, inter_eq_right.mpr hWU]
    have hfix : M.compressed.P U * C.fixed m = C.fixed m := by
      calc
        _ = M.compressed.P U * (M.compressed.P W * C.fixed m) := by rw [hblock]
        _ = M.compressed.P W * C.fixed m := by rw [← mul_assoc, hprod]
        _ = _ := hblock
    have hs := M.compressed.add stripWindow (fun _ => measurableSet_Ico)
      stripWindow_pairwise_disjoint (C.fixed m v)
    change HasSum _ ((M.compressed.P U * C.fixed m) v) at hs
    rwa [hfix] at hs
  · have hz : C.fixed m = 0 := by
      rw [C.fixed_eq, C.rowBeforeStart m (lt_of_not_ge hm) false,
        C.rowBeforeStart m (lt_of_not_ge hm) true, zero_mul, sub_zero, add_zero]
    simpa only [hz, zero_apply, map_zero] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0)

end QG.Scalar.Binding
