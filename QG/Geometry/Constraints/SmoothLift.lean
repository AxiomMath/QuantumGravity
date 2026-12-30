import QG.Geometry.Constraints.Sobolev
import QG.Geometry.Constraints.CutoffApproximation

/-! Smooth fields of finite weighted norm lift to the completed ordered derivative space.
On tests the monotone derivative tuples suffice to bound the maximum norm, because partial
derivatives commute. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

private theorem testDerivatives_perm {a b : List Axis} (h : a.Perm b) (f : Test) :
    testDerivatives a f = testDerivatives b f := by
  induction h with
  | nil => rfl
  | cons i h ih => exact congrArg (testD i) ih
  | swap i j a => exact testD_comm (testDerivatives a f) j i
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem weighted_sorted_entry_le (s d : ℕ) (f : Function3)
    {a : List Axis} (ha : a.SortedLE) (hl : a.length ≤ s) :
    eLpNorm (fun x => bracket x ^ (d + a.length) * spatialDerivative f a x) 4 volume ≤
      weightedNorm s (-3 / 4 - (d : ℝ)) f := by
  let entry (m : ℕ) (b : Fin m → Axis) :=
    if Monotone b then
      eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ ((m : ℝ) - (-3 / 4 - (d : ℝ)) - 3 / 4) *
        spatialDerivative f (List.ofFn b) x) 4 volume
    else 0
  have hexp : (a.length : ℝ) - (-3 / 4 - (d : ℝ)) - 3 / 4 = ((d + a.length : ℕ) : ℝ) := by
    push_cast
    ring
  have he : entry a.length a.get =
      eLpNorm (fun x => bracket x ^ (d + a.length) * spatialDerivative f a x) 4 volume := by
    simp only [entry, ite_eq_left ha.monotone_get, List.ofFn_get, hexp, Real.rpow_natCast, bracket]
  rw [← he]
  calc
    entry a.length a.get ≤ ∑ b : Fin a.length → Axis, entry a.length b :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _)
    _ ≤ ∑ m ∈ Finset.range (s + 1), ∑ b : Fin m → Axis, entry m b :=
      Finset.single_le_sum (f := fun m => ∑ b : Fin m → Axis, entry m b)
        (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

theorem norm_includeTest_le (s d : ℕ) (f : Test) :
    ‖includeTest s d f‖ ≤ (weightedNorm s (-3 / 4 - (d : ℝ)) f).toReal := by
  apply includeTest_norm_le ENNReal.toReal_nonneg
  intro a hl
  let b := a.mergeSort (fun i j => decide (i ≤ j))
  have hp : b.Perm a := List.mergeSort_perm _ _
  have hb : b.SortedLE := List.sortedLE_mergeSort
  rw [← hp.length_eq, ← testDerivatives_perm hp f, componentNorm_eq, testDerivatives_apply]
  exact ENNReal.toReal_mono (weighted_finite s _ f).ne
    (weighted_sorted_entry_le s d f hb (hp.length_eq.trans_le hl))

private theorem spatialDerivative_sub_smooth {f g : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hg : ∀ m : ℕ, ContDiff ℝ m g) (a : List Axis) :
    spatialDerivative (f - g) a = spatialDerivative f a - spatialDerivative g a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative (f - g) a) i = _
    rw [ih]
    funext x
    have hF := (spatial_smooth hf a 1).differentiable one_ne_zero x
    have hG := (spatial_smooth hg a 1).differentiable one_ne_zero x
    change fderiv ℝ (spatialDerivative f a - spatialDerivative g a) x (axis i) = _
    rw [fderiv_sub hF hG]
    rfl

private theorem weightedNorm_sub_le_smooth (s : ℕ) (r : ℝ) {f g : Function3}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hg : ∀ m : ℕ, ContDiff ℝ m g) :
    weightedNorm s r (f - g) ≤ weightedNorm s r f + weightedNorm s r g := by
  unfold weightedNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : Monotone a
  · simp only [ite_eq_left ha, spatialDerivative_sub_smooth hf hg]
    let w (x : Space3) := Real.sqrt (1 + ‖x‖ ^ 2) ^ ((n : ℝ) - r - 3 / 4)
    have he : (fun x => w x * (spatialDerivative f (List.ofFn a) -
        spatialDerivative g (List.ofFn a)) x) =
        (fun x => w x * spatialDerivative f (List.ofFn a) x) -
          (fun x => w x * spatialDerivative g (List.ofFn a) x) := by
      funext x
      simp only [Pi.sub_apply, mul_sub]
    change eLpNorm (fun x => w x * (spatialDerivative f (List.ofFn a) -
      spatialDerivative g (List.ofFn a)) x) 4 volume ≤ _
    rw [he]
    exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  · simp only [ite_eq_right ha, add_zero, le_rfl]

/-- A smooth field of finite weighted norm is represented by a limit of included tests that
eventually agree with the field in each neighborhood. -/
theorem smooth_lift (s d : ℕ) (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (h : weightedNorm s (-3 / 4 - (d : ℝ)) f < ∞) :
    ∃ u : Sob s d, ‖u‖ ≤ (weightedNorm s (-3 / 4 - (d : ℝ)) f).toReal ∧
      ∃ g : ℕ → Test, Tendsto (fun n => includeTest s d (g n)) atTop (𝓝 u) ∧
        ∀ x : Space3, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, hlocal⟩ := exists_schwartz_cutoff_approximation s d f hf h
  let r : ℝ := -3 / 4 - (d : ℝ)
  let error (n : ℕ) : Function3 := f - ⇑(g n)
  let size (n : ℕ) : ℝ≥0∞ := weightedNorm s r (error n)
  have hgs (n m : ℕ) : ContDiff ℝ m (⇑(g n)) := (g n).smooth m
  have hes (n m : ℕ) : ContDiff ℝ m (error n) := (hf m).sub (hgs n m)
  have hsize (n : ℕ) : size n ≠ ∞ :=
    (lt_of_le_of_lt (weightedNorm_sub_le_smooth s r hf (hgs n))
      (ENNReal.add_lt_top.mpr ⟨h, weighted_finite s r (g n)⟩)).ne
  have ht : Tendsto (fun n => (size n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hg
  have hpair (m n : ℕ) :
      dist (includeTest s d (g m)) (includeTest s d (g n)) ≤ (size n).toReal + (size m).toReal := by
    rw [dist_eq_norm, ← map_sub]
    refine (norm_includeTest_le s d (g m - g n)).trans ?_
    have he : (⇑(g m - g n) : Function3) = error n - error m := by
      funext x
      simp only [error, Pi.sub_apply, sub_apply]
      ring
    change (weightedNorm s r (⇑(g m - g n))).toReal ≤ _
    rw [he, ← ENNReal.toReal_add (hsize n) (hsize m)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsize n, hsize m⟩)
      (weightedNorm_sub_le_smooth s r (hes n) (hes m))
  have hC : CauchySeq (fun n => includeTest s d (g n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsmall := (tendsto_order.mp ht).2 (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
    refine ⟨N, fun m hm n hn => (hpair m n).trans_lt ?_⟩
    linarith [hN m hm, hN n hn]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨u, ?_, g, hu, hlocal⟩
  have hlim : Tendsto (fun n => (weightedNorm s r f).toReal + (size n).toReal)
      atTop (𝓝 (weightedNorm s r f).toReal) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  apply le_of_tendsto_of_tendsto hu.norm hlim
  apply Eventually.of_forall
  intro n
  refine (norm_includeTest_le s d (g n)).trans ?_
  have he : (⇑(g n) : Function3) = f - error n := by
    funext x
    simp only [error, Pi.sub_apply]
    ring
  change (weightedNorm s r (⇑(g n))).toReal ≤ (weightedNorm s r f).toReal + (size n).toReal
  have hfinite : weightedNorm s r f ≠ ∞ := h.ne
  rw [he, ← ENNReal.toReal_add hfinite (hsize n)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite, hsize n⟩)
    (weightedNorm_sub_le_smooth s r hf (hes n))

end QG.Geometry
