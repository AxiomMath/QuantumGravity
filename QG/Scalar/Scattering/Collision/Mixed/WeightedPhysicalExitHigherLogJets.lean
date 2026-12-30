import QG.Scalar.Scattering.Collision.Mixed.WeightedMeasuredExitDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Summation of every prescribed finite number of measured exit jets on
one strict occupation reserve. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private physicalRestLogCentre physicalRestLogCentre_spin exitSpinInclusion
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
open private physicalRestLogCentre_val physicalRestLogCentre_mass
  from QG.Scalar.Scattering.Collision.Mixed.WeightedMeasuredExitDerivative
open private markedExitMass continuous_markedExitMass
  from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet

private theorem exists_weightedOrdinaryExit_majorants_through (A₀ : CollisionData)
    (m : ℕ) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      (∀ d, R d ≤ Real.exp (-2)) ∧
      ∀ j ≤ m, ∀ α ≥ (0 : ℝ), ∃ B : ℕ → ℝ, Summable B ∧
        ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
          ∀ (c : Constants) (n : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)),
            markedExitMass c x < 1 →
            ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n
              (ordinaryMeasuredExitLogJet A c n j x hR)‖ ≤ B n := by
  induction m generalizing cap with
  | zero =>
      obtain ⟨R,hA,hP,hC,hR,hB⟩ := exists_weightedOrdinaryMeasuredExitLogJet_majorant A₀ 0 cap hcap
      refine ⟨R,hA,hP,hC,hR,?_⟩
      intro j hj
      have hj₀ : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact hB
  | succ m ih =>
      obtain ⟨R₀,_,hP₀,hC₀,_,hB₀⟩ := ih cap hcap
      obtain ⟨R,hA,hP,hC,hR,hB⟩ :=
        exists_weightedOrdinaryMeasuredExitLogJet_majorant A₀ (m+1) R₀ hP₀
      refine ⟨R,hA,hP,fun d => (hC d).trans (hC₀ d),hR,?_⟩
      intro j hj α hα
      rcases eq_or_lt_of_le hj with h | h
      · subst j
        exact hB α hα
      · obtain ⟨B,hBs,hBB⟩ := hB₀ j (Nat.le_of_lt_succ h) α hα
        exact ⟨B,hBs,fun A hχ hR => hBB A hχ (fun d => (hR d).trans (hC d))⟩

/-- The measured jet carries the exact ordinary output spin maps and the
added mark with its original exponential occupation factor. -/
def weightedPhysicalExitLogJet (A : CollisionData) (c : Constants) (α : ℝ)
    (hA : A.Rs ≤ 1/2) (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)) (j : ℕ) (x : ℝ) : ExitColumn :=
  (∑' n : ℕ, (Real.exp (α*n) : ℂ) • exitSpinInclusion n
    (ordinaryMeasuredExitLogJet A c n j x (hR n))) +
    (Real.exp α : ℂ) • exitSpinInclusion 1 (markedMeasuredExitLogJet A c j x hA)

theorem weightedPhysicalExitLogJet_zero (A : CollisionData) (c : Constants) (α : ℝ)
    (hA : A.Rs ≤ 1/2) (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)) (x : ℝ) :
    weightedPhysicalExitLogJet A c α hA hR 0 x =
      fixedTotalWeightedPhysicalMixedColumn A c α (physicalRestLogCentre c x) := by
  unfold weightedPhysicalExitLogJet fixedTotalWeightedPhysicalMixedColumn
    fixedTotalPhysicalOrdinaryColumnTerm fixedTotalPhysicalAddedColumnTerm exitSpinInclusion
  simp only [ordinaryMeasuredExitLogJet_zero, markedMeasuredExitLogJet_zero,
    physicalRestLogCentre_spin, physicalRestLogCentre_val]
  rfl

/-- Successively differentiable prescribed jets give finite smoothness
on the open parameter domain. The top jet is required to be continuous. -/
theorem contDiffOn_of_prescribed_logJets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : IsOpen S) (J : ℕ → ℝ → E) (m : ℕ)
    (hCont : ∀ j ≤ m, ContinuousOn (J j) S)
    (hD : ∀ j < m, ∀ x ∈ S, HasDerivAt (J j) (J (j+1) x) x) :
    ContDiffOn ℝ m (J 0) S := by
  induction m generalizing J with
  | zero => exact contDiffOn_zero.mpr (hCont 0 le_rfl)
  | succ m ih =>
      have h0 : ∀ x ∈ S, HasDerivAt (J 0) (J 1 x) x := hD 0 (Nat.zero_lt_succ m)
      have hS₁ := ih (fun j => J (j+1)) (fun j hj => hCont (j+1) (Nat.succ_le_succ hj))
        (fun j hj => hD (j+1) (Nat.succ_lt_succ hj))
      have hDer : ContDiffOn ℝ (m : ℕ) (deriv (J 0)) S :=
        hS₁.congr (fun x hx => (h0 x hx).deriv)
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hS]
      exact ⟨fun x hx => (h0 x hx).differentiableAt.differentiableWithinAt, by simp, hDer⟩

set_option maxHeartbeats 2500000 in
/-- The original weighted bare column and all its prescribed jets through
order `m` share one reserve. The local derivatives differentiate the
exact measured spin-normalized ordinary series and the added mark. -/
theorem exists_weightedPhysicalExitLogJets (A₀ : CollisionData) (m : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
        ∃ hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2),
          let S := {x | markedExitMass c x < 1}
          let J := weightedPhysicalExitLogJet A c α hA hR
          (∀ j ≤ m, ∀ x ∈ S, HasDerivAt (J j) (J (j+1) x) x) ∧
          (∀ x ∈ S, (fixedTotalWeightDecode α hα).compLp (J 0 x) =
            fixedTotalPhysicalMixedColumnLp A c (physicalRestLogCentre c x)) ∧
          ContDiffOn ℝ m (J 0) S := by
  obtain ⟨R₀,_,hR₀p,hR₀c,hValue⟩ := exists_fixedTotalWeightedPhysicalMixedColumn_bound cap hcap
  obtain ⟨R,hRa,hRp,hRc,hSmall,hBudget⟩ := exists_weightedOrdinaryExit_majorants_through
    A₀ (m+1) R₀ hR₀p
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (hR₀c d),?_⟩
  intro A hχ hR c α hα hA
  let hCut (n : ℕ) : A.R (2+(2+n)) ≤ Real.exp (-2) := (hR _).trans (hSmall _)
  refine ⟨hCut,?_⟩
  intro S J
  have hOpen : IsOpen S :=
    isOpen_lt (continuous_markedExitMass c) continuous_const
  have hJ (j : ℕ) (hj : j ≤ m) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (J j) (J (j+1) x) x := by
    obtain ⟨B,hBs,hB⟩ := hBudget (j+1) (Nat.succ_le_succ hj) α hα
    obtain ⟨B₀,hB₀s,hB₀⟩ := hBudget j (hj.trans (Nat.le_succ m)) α hα
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hx)
    let F (n : ℕ) (y : ℝ) := (Real.exp (α*n) : ℂ) • exitSpinInclusion n
      (ordinaryMeasuredExitLogJet A c n j y (hCut n))
    let E (n : ℕ) (y : ℝ) := (Real.exp (α*n) : ℂ) • exitSpinInclusion n
      (ordinaryMeasuredExitLogJet A c n (j+1) y (hCut n))
    have hOp (n : ℕ) (y : ℝ) : HasDerivAt (F n) (E n y) y :=
      ((((Real.exp (α*n) : ℂ) • exitSpinInclusion n)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_ordinaryMeasuredExitLogJet A c n j y (hCut n))
    have h0 : Summable (fun n => F n x) :=
      hB₀s.of_norm_bounded fun n => hB₀ A hχ hR c n x (hCut n) hx
    have hxB : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
    have hSum := hasDerivAt_tsum_of_isPreconnected hBs Metric.isOpen_ball
      (convex_ball x δ).isPreconnected (fun n y _ => hOp n y)
      (fun n y hy => hB A hχ hR c n y (hCut n) (hball hy)) hxB h0 hxB
    have hMark :=
      ((((Real.exp α : ℂ) • exitSpinInclusion 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_markedMeasuredExitLogJet A c j x hA hx)
    exact hSum.add hMark
  refine ⟨hJ,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,_,hVal⟩ := hValue c α hα
    have hSum := (hVal A (fun d => (hR d).trans (hRc d)) hA (physicalRestLogCentre c x)
      (by rwa [physicalRestLogCentre_mass])).1.of_norm
    change (fixedTotalWeightDecode α hα).compLp
      (weightedPhysicalExitLogJet A c α hA hCut 0 x) =
        fixedTotalPhysicalMixedColumnLp A c (physicalRestLogCentre c x)
    rw [weightedPhysicalExitLogJet_zero]
    exact fixedTotalWeightedPhysicalMixedColumn_decode A c (physicalRestLogCentre c x) hα hSum
  · apply contDiffOn_of_prescribed_logJets hOpen J m
    · exact fun j hj x hx => (hJ j hj x hx).continuousAt.continuousWithinAt
    · exact fun j hj => hJ j hj.le

end QG.Scalar.Scattering
