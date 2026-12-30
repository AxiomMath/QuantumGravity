import QG.Scalar.Measurements.Stations.Pulses.StationMomentCore

/-! Propagation and norm growth on the bounded number columns. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert}

def stationMomentGrade (T : Columns H (ι → ℕ)) (m : ℕ) : Submodule ℂ H.E :=
  Submodule.span ℂ {x | ∃ (n : ι → ℕ) (v : T.rem.E), (∀ i, n i ≤ m) ∧ T.V n v = x}

private def stationMomentGradeNumber {m : ℕ} (r : ι → Fin (m+1)) : ι → ℕ :=
  fun i => (r i).val

private theorem stationMomentGrade_sum (T : Columns H (ι → ℕ)) {m : ℕ} {v : H.E}
    (hv : v ∈ stationMomentGrade T m) :
    ∃ f : (ι → Fin (m+1)) → T.rem.E, (∑ r, T.V (stationMomentGradeNumber r) (f r)) = v := by
  let S : ((ι → Fin (m+1)) → T.rem.E) →ₗ[ℂ] H.E :=
    { toFun := fun f => ∑ r, T.V (stationMomentGradeNumber r) (f r)
      map_add' := by intro f g; simp [Finset.sum_add_distrib]
      map_smul' := by intro c f; simp [Finset.smul_sum] }
  have hle : stationMomentGrade T m ≤ LinearMap.range S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, z, hn, rfl⟩
    let r (i : ι) : Fin (m+1) := ⟨n i, Nat.lt_succ_of_le (hn i)⟩
    let f : (ι → Fin (m+1)) → T.rem.E := Pi.single r z
    refine ⟨f, ?_⟩
    change (∑ k, T.V (stationMomentGradeNumber k) (f k)) = T.V n z
    rw [Finset.sum_eq_single r]
    · rw [show f r = z by simp [f]]
      rfl
    · intro k _ hk
      simp [f, Pi.single_eq_of_ne hk]
    · simp
  exact hle hv

omit [Fintype ι] in
private theorem stationMomentGrade_norm_sq {α : Type} (T : Columns H (ι → ℕ))
    (s : Finset α) (n : α → ι → ℕ) (hn : Set.InjOn n s) (v : α → T.rem.E) :
    ‖∑ i ∈ s, T.V (n i) (v i)‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ i ∈ s, ∑ j ∈ s, ⟪T.V (n j) (v j), T.V (n i) (v i)⟫_ℂ).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hji =>
    T.orthogonal _ _ (fun h => hji (hn hj hi h)) _ _]
  rw [(T.V (n i)).inner_map_map]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm

private theorem stationMomentGrade_step_norm (s : Bool) (k : ℕ) (up : Bool) :
    ‖stationMomentStep s k up‖ = Real.sqrt (if up then (k:ℝ)+1 else k) := by
  cases s <;> cases up <;> simp [stationMomentStep, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem stationMomentGrade_shift_norm (T : Columns H (ι → ℕ)) (m : ℕ) (i : ι)
    (s up : Bool) (f : (ι → Fin (m+1)) → T.rem.E) :
    ‖∑ r, stationMomentStep s (r i).val up •
        T.V (changeNumber (stationMomentGradeNumber r) i
          (if up then (r i).val+1 else (r i).val-1)) (f r)‖ ≤
      Real.sqrt ((m:ℝ)+1) * ‖∑ r, T.V (stationMomentGradeNumber r) (f r)‖ := by
  let S := (Finset.univ : Finset (ι → Fin (m+1))).filter fun r => up = true ∨ 0 < (r i).val
  let D := Real.sqrt ((m:ℝ)+1)
  let label (r : ι → Fin (m+1)) :=
    changeNumber (stationMomentGradeNumber r) i (if up then (r i).val+1 else (r i).val-1)
  let c (r : ι → Fin (m+1)) := stationMomentStep s (r i).val up
  have hlabel : Set.InjOn label S := by
    intro r hr t ht he
    funext j
    apply Fin.ext
    have hcoord := congrFun he j
    by_cases hj : j = i
    · subst j
      have hrpos := (Finset.mem_filter.mp hr).2
      have htpos := (Finset.mem_filter.mp ht).2
      simp only [label, changeNumber, Function.update_self] at hcoord
      cases up with
      | false =>
        have hp : 0 < (r i).val := hrpos.resolve_left Bool.false_ne_true
        have hq : 0 < (t i).val := htpos.resolve_left Bool.false_ne_true
        change (r i).val - 1 = (t i).val - 1 at hcoord
        omega
      | true =>
        change (r i).val + 1 = (t i).val + 1 at hcoord
        omega
    · simpa [label, changeNumber, Function.update_of_ne hj, stationMomentGradeNumber] using hcoord
  have hbase : Function.Injective (stationMomentGradeNumber (ι := ι) (m := m)) := by
    intro r t h
    exact funext fun j => Fin.ext (congrFun h j)
  have hin := stationMomentGrade_norm_sq T Finset.univ stationMomentGradeNumber hbase.injOn f
  have hsum : (∑ r, c r • T.V (label r) (f r)) =
      ∑ r ∈ S, T.V (label r) (c r • f r) := by
    simp_rw [map_smul]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun r _ hr => ?_
    cases hu : up with
    | false =>
      have hz : (r i).val = 0 := by
        by_contra hp
        exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Nat.pos_of_ne_zero hp)⟩)
      simp [c, hu, hz, stationMomentStep]
    | true => exact (hr (by simp [S, hu])).elim
  have hcoef (r : ι → Fin (m+1)) : ‖c r‖ ≤ D := by
    have hr : ((r i).val : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (r i).isLt
    change ‖stationMomentStep s (r i).val up‖ ≤ D
    rw [stationMomentGrade_step_norm]
    apply Real.sqrt_le_sqrt
    cases up with
    | false =>
      change ((r i).val : ℝ) ≤ (m : ℝ)+1
      linarith
    | true =>
      change ((r i).val : ℝ)+1 ≤ (m : ℝ)+1
      linarith only [hr]
  change ‖∑ r, c r • T.V (label r) (f r)‖ ≤ D * _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [hsum, stationMomentGrade_norm_sq T S label hlabel]
  calc
    (∑ r ∈ S, ‖c r • f r‖^2) ≤ ∑ r ∈ S, (D * ‖f r‖)^2 := by
      refine Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hcoef r) (norm_nonneg _)
    _ = D^2 * ∑ r ∈ S, ‖f r‖^2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ D^2 * ∑ r, ‖f r‖^2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _)
        (sq_nonneg _)
    _ = _ := by rw [← hin, mul_pow]

theorem stationMomentGrade_bounds (T : Columns H (ι → ℕ))
    (R : ι × Bool → Module.End ℂ H.E)
    (h : StationMomentLadder (fun n => T.V n) R) :
    Monotone (stationMomentGrade T) ∧
    (∀ v : H.E, v ∈ stationMomentCore (fun n => T.V n) ↔ ∃ m, v ∈ stationMomentGrade T m) ∧
    ∀ (i : ι × Bool) (m : ℕ) (v : H.E), v ∈ stationMomentGrade T m →
      R i v ∈ stationMomentGrade T (m+1) ∧ ‖R i v‖ ≤ 2*Real.sqrt ((m:ℝ)+1)*‖v‖ := by
  have hmono : Monotone (stationMomentGrade T) := by
    intro m k hmk
    refine Submodule.span_mono ?_
    rintro _ ⟨n, v, hn, rfl⟩
    exact ⟨n, v, fun i => (hn i).trans hmk, rfl⟩
  have hcore : stationMomentCore (fun n => T.V n) = ⨆ m, stationMomentGrade T m := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨n, v⟩, rfl⟩
      apply le_iSup (stationMomentGrade T) (∑ i, n i)
      exact Submodule.subset_span ⟨n, v, fun i =>
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i), rfl⟩
    · refine iSup_le fun m => Submodule.span_le.mpr ?_
      rintro _ ⟨n, v, _, rfl⟩
      exact Submodule.subset_span ⟨(n, v), rfl⟩
  refine ⟨hmono, fun v => ?_, ?_⟩
  · rw [hcore, Submodule.mem_iSup_of_directed _ hmono.directed_le]
  · rintro ⟨i, s⟩ m v hv
    have hprop : stationMomentGrade T m ≤ (stationMomentGrade T (m+1)).comap (R (i,s)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, z, hn, rfl⟩
      have hshift {k : ℕ} (hk : k ≤ m+1) :
          T.V (changeNumber n i k) z ∈ stationMomentGrade T (m+1) := by
        refine Submodule.subset_span ⟨changeNumber n i k, z, ?_, rfl⟩
        intro j
        by_cases hj : j = i
        · subst j
          simpa [changeNumber] using hk
        · simpa [changeNumber, Function.update_of_ne hj] using (hn j).trans (Nat.le_succ m)
      change R (i,s) (T.V n z) ∈ stationMomentGrade T (m+1)
      rw [h i s n z]
      exact (stationMomentGrade T (m+1)).add_mem
        ((stationMomentGrade T (m+1)).smul_mem _ (hshift (Nat.succ_le_succ (hn i))))
        ((stationMomentGrade T (m+1)).smul_mem _ (hshift (by have := hn i; omega)))
    refine ⟨hprop hv, ?_⟩
    obtain ⟨f, rfl⟩ := stationMomentGrade_sum T hv
    rw [map_sum]
    simp_rw [h i s, Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans ((add_le_add
      (stationMomentGrade_shift_norm T m i s true f)
      (stationMomentGrade_shift_norm T m i s false f)).trans_eq ?_)
    ring

end QG.Scalar.Measurements.Stations
