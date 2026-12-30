import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation

/-! Fixed-row separation for the full old image and the moving successor copies. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open scoped InnerProductSpace

namespace QG.Scalar.Binding.MovingFixedSeparation

open GlobalTableSpectrum (floor)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {j : ℕ} {C τ : ℝ} (D : OccupiedReserve x p j C τ)

local notation "L" => RowProjections.aggregate x p (floor j) false
local notation "R" => RowProjections.aggregate x p (floor j) true
local notation "M₀" => D.fixed.moving
local notation "F" => D.fixed.fixed

theorem moving_vacancy_zero {I : Set ℝ} (V : Vacancy x I) {e : x.H.E} (he : V.reads e) :
    M₀ e = 0 := by
  have hb : M₀ * R = M₀ := by
    simpa only [star_mul, D.fixed.project.1.star_eq,
      (RowProjections.aggregateProjection x p (floor j) true).1.star_eq] using congrArg star D.fixed.below
  rw [← DFunLike.congr_fun hb e]
  change M₀ (R e) = 0
  rw [D.aggregate_vacancy_zero true V he, map_zero]

theorem reserve_fixed_vacancy_zero {I : Set ℝ} (V : Vacancy x I) {e : x.H.E} (he : V.reads e) :
    F e = 0 := by
  change L e + (R e - M₀ e) = 0
  rw [D.aggregate_vacancy_zero false V he, D.aggregate_vacancy_zero true V he,
    moving_vacancy_zero D V he, sub_self, add_zero]

theorem fixed_vacancy_zero (rows : BindingReserveInputs.Data x p j C τ)
    {I : Set ℝ} (V : Vacancy x I) {e : x.H.E} (he : V.reads e) :
    rows.fixed.fixed e = 0 :=
  reserve_fixed_vacancy_zero (.original rows) V he

/-- For a reserve vector plus a physical scalar defect, both fixed copies
vanish and the moving projection returns exactly the reserve vector. -/
theorem split_old_vector {u e : x.H.E} (hu : M₀ u = u) {I : Set ℝ} (V : Vacancy x I)
    (he : V.reads e) : F (u + e) = 0 ∧ R (u + e) = M₀ (u + e) ∧ M₀ (u + e) = u := by
  have hr : R u = u := by
    calc
      R u = R (M₀ u) := congrArg R hu.symm
      _ = M₀ u := DFunLike.congr_fun D.fixed.below u
      _ = u := hu
  have hl : L u = 0 := by
    have h := RowProjections.aggregateApart x p (floor j)
      (GlobalTableSpectrum.pairwiseRows p x D.enclosure) (by decide : false ≠ true)
    have heq : L (R u) = 0 := DFunLike.congr_fun h u
    rwa [hr] at heq
  have hf : F u = 0 := by
    change L u + (R u - M₀ u) = 0
    rw [hl, hr, hu, sub_self, add_zero]
  simp [hf, reserve_fixed_vacancy_zero D V he, hr, hu, moving_vacancy_zero D V he,
    D.aggregate_vacancy_zero true V he]

/-- Separation on each full block passes through the Hilbert sum of the old
heads. Each defect can use its own physical vacancy bank. -/
theorem old_image {P : ℕ → Op x.H} {image : Op x.H}
    (hsum : ∀ v, HasSum (fun n => P n v) (image v))
    (hsplit : ∀ n (v : x.H.E), ∃ (u e : x.H.E) (I : Set ℝ) (V : Vacancy x I),
      M₀ u = u ∧ V.reads e ∧ P n v = u + e) :
    F * image = 0 ∧ R * image = M₀ * image := by
  have hs (n : ℕ) (v : x.H.E) : F (P n v) = 0 ∧ R (P n v) = M₀ (P n v) := by
    obtain ⟨u, e, I, V, hu, he, h⟩ := hsplit n v
    rw [h]
    exact ⟨(split_old_vector D hu V he).1, (split_old_vector D hu V he).2.1⟩
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    exact ((hsum v).mapL F).unique (hasSum_zero.congr_fun fun n => (hs n v).1)
  · apply ContinuousLinearMap.ext
    intro v
    exact ((hsum v).mapL R).unique (((hsum v).mapL M₀).congr_fun fun n => (hs n v).2)

open MovingVacancyGeometry (oldStrip lateStrip)

/-- If both families' heads are separated from the fixed image, the same
holds at every depth by the physical scalar reads. -/
theorem occupied_fixes_reserve {P Q : ℕ → Op x.H} {bound : ℕ → ℝ}
    (A : MovingPhysicalInstallation.Data p P Q bound)
    (oldHead : ∀ n v, F (P n v) = 0) (lateHead : ∀ n v, F (Q n v) = 0) (v : x.H.E) :
    MovingCompletion.unitary A.completion (F v) = F v := by
  have hF : IsSelfAdjoint F := (FixedRowProjections.aggregateFixedProjection p x (floor j) M₀
    D.fixed.project (GlobalTableSpectrum.pairwiseRows p x D.enclosure) D.fixed.below).1
  have reverse_zero (T : Op x.H) (hT : IsSelfAdjoint T) (h : ∀ u, F (T u) = 0) : T (F v) = 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right, ← T.adjoint_inner_left, hT.adjoint_eq, ← ContinuousLinearMap.adjoint_inner_left,
      hF.adjoint_eq, h, inner_zero_left]
  apply MovingCompletion.fixes_outside A.completion
  · intro k n
    apply reverse_zero _ (A.old.projection k n).1
    intro u
    cases k with
    | zero =>
      rw [MovingPhysicalLevels.head_eq p .old bound A.oldHeads A.oldApart, oldHead]
    | succ k =>
      exact reserve_fixed_vacancy_zero D _ (MovingPhysicalLevels.reads p .old bound A.oldHeads A.oldApart n k u)
  · intro k n
    apply reverse_zero _ (A.late.projection k n).1
    intro u
    cases k with
    | zero =>
      rw [MovingPhysicalLevels.head_eq p .late bound A.lateHeads A.lateApart, lateHead]
    | succ k =>
      exact reserve_fixed_vacancy_zero D _ (MovingPhysicalLevels.reads p .late bound A.lateHeads A.lateApart n k u)

/-- The original table specialization used by the registered binding. -/
theorem occupied_fixes_fixed (rows : BindingReserveInputs.Data x p j C τ)
    {P Q : ℕ → Op x.H} {bound : ℕ → ℝ}
    (A : MovingPhysicalInstallation.Data p P Q bound)
    (oldHead : ∀ n v, rows.fixed.fixed (P n v) = 0)
    (lateHead : ∀ n v, rows.fixed.fixed (Q n v) = 0) (v : x.H.E) :
    MovingCompletion.unitary A.completion (rows.fixed.fixed v) = rows.fixed.fixed v :=
  occupied_fixes_reserve (.original rows) A oldHead lateHead v

/-- A physical split on each full old head supplies both aggregate
identities and the exact defect required at every late projection. -/
def installation {P Q : ℕ → Op x.H} {f : Factors x}
    (K : FixedCompression.Completion D.fixed f)
    {bound : ℕ → ℝ} (A : MovingPhysicalInstallation.Data p P Q bound)
    (installed : MovingCompletion.unitary A.completion = f.occupied)
    (price : ∃ C > (0 : ℝ), ∀ n, |bound n - MovingVacancyGeometry.defectReference p n| ≤ C)
    (split : ∀ n (v : x.H.E), ∃ (u e : x.H.E), M₀ u = u ∧
      (MovingVacancyBanks.bank x (oldStrip p) lateStrip bound (.defect n)).reads e ∧ P n v = u + e) :
    MovingInstallation.Inputs (M := FixedCompression.assignment D.fixed K) (Q := Q) A.completion := by
  have hs := old_image D A.imageSum fun n v => by
    obtain ⟨u, e, hu, he, hup⟩ := split n v
    exact ⟨u, e, _, _, hu, he, hup⟩
  refine A.installation installed hs.1 hs.2 price ?_
  intro n v
  have eqHead := MovingInstallation.old_head A.completion installed
    (funext (MovingPhysicalLevels.head_eq p .late bound A.lateHeads A.lateApart)) n
  have he : P n (f.occupied.symm v) = f.occupied.symm (Q n v) := by
    rw [← MovingPhysicalLevels.head_eq p .old bound A.oldHeads A.oldApart n]
    change A.completion.old.level 0 n (f.occupied.symm v) = _
    rw [eqHead]
    change f.occupied.symm (Q n (f.occupied (f.occupied.symm v))) = _
    rw [f.occupied.apply_symm_apply]
  obtain ⟨u, e, hu, hv, h⟩ := split n (f.occupied.symm v)
  rw [he] at h
  rw [h]
  have hm := (split_old_vector D hu _ hv).2.2
  change (MovingVacancyBanks.bank x (oldStrip p) lateStrip bound (.defect n)).reads
    (u + e - M₀ (u + e))
  rw [hm, add_sub_cancel_left]
  exact hv

end QG.Scalar.Binding.MovingFixedSeparation
