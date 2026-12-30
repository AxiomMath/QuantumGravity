import QG.Scalar.Fields.Returns.Sharp.SharpRowAnnular
import QG.Canonical.BlackHoles.BindingRanges

/-! Cut-coordinate disjointness of appended tensor shells and the scalar
vacancy chains used by the binding and old placement. -/
noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH
open QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c}

/-- Pointwise disjoint sector supports are orthogonal in the realized norm. -/
theorem inner_eq_zero_of_wave_disjoint {v u : x.H.E}
    (h : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → x.F.wave n u k σ = 0) :
    ⟪v,u⟫_ℂ = 0 := by
  apply (x.F.inner v u).unique
  have hz (n : ℕ) : sectorInner (x.F.wave n v) (x.F.wave n u) = 0 := by
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [h n] with k hk
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hv : x.F.wave n v k σ = 0
    · simp [hv]
    · simp [hk σ hv]
  simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)

theorem projection_annihilates_of_inner {P : Op x.H} (hP : Body.project P)
    {v : x.H.E} (h : ⟪v,P v⟫_ℂ = 0) : P v = 0 := by
  have hz : ⟪P v,P v⟫_ℂ = ⟪v,P v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.1.adjoint_eq]
    exact congrArg (fun u => ⟪v,u⟫_ℂ) (DFunLike.congr_fun hP.2 v)
  exact inner_self_eq_zero.mp (hz.trans h)

/-- A sector vector containing at least one tensor leg is orthogonal to
all scalar vacancy vectors, independently of their shapes and energies. -/
theorem inner_eq_zero_of_vacancy {I : Set ℝ} {V : Vacancy x I} {v u : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → ∃ j, σ j ≠ sc)
    (hu : V.reads u) : ⟪v,u⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_disjoint
  have ht {n : ℕ} {P : Patch n} (hP : P.wave x I u) :
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → x.F.wave n u k σ = 0 := by
    filter_upwards [hv n, hP] with k hk hku
    intro σ hσ
    by_contra hz
    obtain ⟨j,hj⟩ := hk σ hσ
    exact hj ((hku σ hz).2.2.2 j).1
  intro n
  by_cases h5 : n = 5
  · subst n
    exact ht hu.2.1
  by_cases h6 : n = 6
  · subst n
    exact ht hu.2.2
  filter_upwards [hu.1 n h5 h6] with k hk σ _
  exact congrFun hk σ

/-- Vacancies occupy only sectors five and six. A packet supported above
six particles is orthogonal to every vacancy, with either spin allowed. -/
theorem inner_eq_zero_of_vacancy_count {I : Set ℝ} {V : Vacancy x I} {v u : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n)
    (hu : V.reads u) : ⟪v,u⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_disjoint
  intro n
  by_cases hc : 6 < n
  · have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    filter_upwards [hu.1 n h5 h6] with k hk σ _
    exact congrFun hk σ
  · filter_upwards [hv n] with k hk σ hσ
    exact (hc (hk σ hσ)).elim

theorem tensor_of_sharpSpectator {δ : ℝ} {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → ∃ j, σ j ≠ sc := by
  intro n
  filter_upwards [hv n] with k hk σ hσ
  obtain ⟨j,hj,_⟩ := (hk σ hσ).2
  exact ⟨j,hj⟩

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

/-- The binding fixes a vector orthogonal to the two row projections and
all five- or six-scalar vacancies. -/
theorem binding_fixed_of_table_vacancy (D : Binding M) {v : x.H.E}
    (hP : ∀ side, M.P side v = 0)
    (hv : ∀ {I : Set ℝ} {V : Vacancy x I} {u}, V.reads u → ⟪v,u⟫_ℂ = 0) :
    f.binding v = v ∧ f.binding.symm v = v := by
  have hm : M.moving v = 0 := by
    apply projection_annihilates_of_inner M.reserved.1
    have he := DFunLike.congr_fun M.reserved.2 v
    change M.P true (M.moving v) = M.moving v at he
    rw [← he, ← ContinuousLinearMap.adjoint_inner_left, (M.rows true).1.1.adjoint_eq,
      hP true, inner_zero_left]
  have hf : M.fixed v = 0 := by
    rw [M.pa]
    change M.P false v + (M.P true v - M.moving v) = 0
    simp only [hP, hm, sub_self, add_zero]
  have hfix : f.binding v = v := by
    apply D.identityOutside
    · intro j m
      cases j with
      | zero =>
        rw [D.firstHead]
        have he := DFunLike.congr_fun (D.compression.fixedBelow m) v
        change D.compression.fixed m (M.fixed v) = D.compression.fixed m v at he
        simpa only [hf, map_zero] using he.symm
      | succ j =>
        exact projection_annihilates_of_inner (D.firstChain.projection (j+1) m)
          (hv (D.firstWave m j v))
    · rintro j ⟨m,i⟩
      exact projection_annihilates_of_inner (D.assignedChain.projection j (m,i))
        (hv (D.assignedWave m i j v))
  exact ⟨hfix, f.binding.injective (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hfix.symm)⟩

/-- Both orientations of the canonical binding fix the appended enclosure.
The source heads belong to the fixed table, and every other level is a
five- or six-scalar vacancy. -/
theorem sharpSpectator_binding_fixed (D : Binding M) {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ) :
    f.binding v = v ∧ f.binding.symm v = v :=
  binding_fixed_of_table_vacancy D (sharpSpectator_row_annihilation M hδ hv)
    (inner_eq_zero_of_vacancy (tensor_of_sharpSpectator hv))

/-- The old placement is fixed by the actual table, vacancy and late-head
orthogonality tests. -/
theorem occupied_fixed_of_table_vacancy {Q : ℕ → Op x.H}
    {O : QG.Canonical.LateRanges.OldImage M Q} (D : Moving O) {v : x.H.E}
    (hP : M.P true v = 0)
    (hv : ∀ {I : Set ℝ} {V : Vacancy x I} {u}, V.reads u → ⟪v,u⟫_ℂ = 0)
    (hQ : ∀ j, Body.project (Q j)) (hApart : Pairwise (fun i j => Q i * Q j = 0))
    (hLate : ∀ j, Q j v = 0) : f.occupied v = v ∧ f.occupied.symm v = v := by
  have hfix : f.occupied v = v := by
    apply D.identityOutside
    · intro k j
      cases k with
      | succ k =>
        exact projection_annihilates_of_inner (D.oldChain.projection (k+1) j)
          (hv (D.oldWave j k v))
      | zero =>
        let u := f.occupied.symm (Q j (f.occupied v))
        have hu : O.image u = u := O.onBlock hQ hApart j (f.occupied v)
        have he := DFunLike.congr_fun O.good u
        change M.P true (O.image u) = M.moving (O.image u) at he
        rw [hu] at he
        have hmov : ⟪v,M.moving u⟫_ℂ = 0 := by
          rw [← he, ← ContinuousLinearMap.adjoint_inner_left,
            (M.rows true).1.1.adjoint_eq, hP, inner_zero_left]
        have hdef := hv (D.oldDefect j (f.occupied v))
        change ⟪v,(1-M.moving) u⟫_ℂ = 0 at hdef
        change ⟪v,u-M.moving u⟫_ℂ = 0 at hdef
        rw [inner_sub_right, hmov, sub_zero] at hdef
        apply projection_annihilates_of_inner (D.oldChain.projection 0 j)
        rw [D.oldHead]
        exact hdef
    · intro k j
      cases k with
      | zero => rw [D.lateHead]; exact hLate j
      | succ k =>
        exact projection_annihilates_of_inner (D.lateChain.projection (k+1) j)
          (hv (D.lateWave j k v))
  exact ⟨hfix, f.occupied.injective (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hfix.symm)⟩

/-- The old placement fixes a tensor-enclosed vector once the full late-clock
heads are excluded by their own physical support. -/
theorem sharpSpectator_occupied_fixed {Q : ℕ → Op x.H} {O : QG.Canonical.LateRanges.OldImage M Q}
    (D : Moving O) {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (hQ : ∀ j, Body.project (Q j)) (hApart : Pairwise (fun i j => Q i * Q j = 0))
    (hLate : ∀ j, Q j v = 0) : f.occupied v = v ∧ f.occupied.symm v = v :=
  occupied_fixed_of_table_vacancy D (sharpSpectator_row_annihilation M hδ hv true)
    (inner_eq_zero_of_vacancy (tensor_of_sharpSpectator hv)) hQ hApart hLate

end QG.Scalar.Fields
