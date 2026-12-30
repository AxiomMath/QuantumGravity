import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Extension by zero of the time jets of the residual. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Retain the residual before time `b` and set it to zero from time `b` onward. -/
noncomputable def stationCellZeroTime (b : ℝ) (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 < b then g z else 0

private theorem timeJet_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => iteratedDeriv j (fun t => g (t,z.2)) z.1) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ j ih =>
    let F (z : ℝ × ℝ) := iteratedDeriv j (fun t => g (t,z.2)) z.1
    have hF : ContDiff ℝ ∞ F := ih
    have hFormula :
        (fun z : ℝ × ℝ => iteratedDeriv (j+1) (fun t => g (t,z.2)) z.1) =
          fun z => fderiv ℝ F z (1,0) := by
      funext z
      rcases z with ⟨t,x⟩
      rw [iteratedDeriv_succ]
      have hSlice := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
      exact ((hF.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t hSlice).deriv
    rw [hFormula]
    exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem hasDerivAt_zeroAfter {f : ℝ → ℝ} {b t v : ℝ}
    (hf : HasDerivAt f v t) (hb : f b = 0) (hv : t = b → v = 0) :
    HasDerivAt (fun y => if y < b then f y else 0) (if t < b then v else 0) t := by
  rcases lt_trichotomy t b with hlt | heq | hgt
  · have he : (fun y => if y < b then f y else 0) =ᶠ[𝓝 t] f :=
      (gt_mem_nhds hlt).mono fun _ hy => ite_eq_left hy
    rwa [ite_eq_left hlt, he.hasDerivAt_iff]
  · subst t
    have hf' : HasDerivAt f 0 b := hv rfl ▸ hf
    let G := fun y => if y < b then f y else 0
    have hLeft : HasDerivWithinAt G 0 (Iic b) b := by
      refine hf'.hasDerivWithinAt.congr_of_mem (fun y hy => ?_) (le_refl b)
      rcases lt_or_eq_of_le (mem_Iic.mp hy) with hy | heq
      · exact ite_eq_left hy
      · subst y
        simp [G, hb]
    have hRight : HasDerivWithinAt G 0 (Ici b) b := by
      refine (hasDerivAt_const b (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy => ite_eq_right (not_lt_of_ge hy)) (le_refl b)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, lt_irrefl, ite_false, G]
      using hLeft.union hRight
  · have he : (fun y => if y < b then f y else 0) =ᶠ[𝓝 t] (fun _ => 0) :=
      (lt_mem_nhds hgt).mono fun _ hy => ite_eq_right (not_lt_of_ge hy.le)
    rw [ite_eq_right (not_lt_of_ge hgt.le), he.hasDerivAt_iff]
    exact hasDerivAt_const t 0

theorem stationCellZeroTime_jet {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {b : ℝ} {d : ℕ}
    (hz : ∀ j < d, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ∀ j < d,
      let G := fun z : ℝ × ℝ => iteratedDeriv j (fun t => stationCellZeroTime b g (t,z.2)) z.1
      G = stationCellZeroTime b (fun z => iteratedDeriv j (fun t => g (t,z.2)) z.1) ∧
      Continuous G ∧ tsupport G ⊆ tsupport g ∩ {z | z.1 ≤ b} ∧
      HasCompactSupport G ∧ MemLp G 2 volume ∧
      (j+1 < d → ∀ x t, HasDerivAt (fun y => G (y,x))
        (iteratedDeriv (j+1) (fun y => stationCellZeroTime b g (y,x)) t) t) := by
  let D (j : ℕ) (z : ℝ × ℝ) := iteratedDeriv j (fun t => g (t,z.2)) z.1
  have hStep (j : ℕ) (hj : j+1 < d) (x t : ℝ) :
      HasDerivAt (fun y => stationCellZeroTime b (D j) (y,x))
        (stationCellZeroTime b (D (j+1)) (t,x)) t := by
    have hSmooth := (timeJet_contDiff hg j).comp (contDiff_id.prodMk (contDiff_const (c := x)))
    have hDeriv : HasDerivAt (fun y => D j (y,x)) (D (j+1) (t,x)) t := by
      change HasDerivAt (iteratedDeriv j (fun y => g (y,x)))
        (iteratedDeriv (j+1) (fun y => g (y,x)) t) t
      rw [iteratedDeriv_succ]
      exact (hSmooth.differentiable (by simp) t).hasDerivAt
    refine hasDerivAt_zeroAfter (t := t) hDeriv (hz j (Nat.lt_of_succ_lt hj) x) ?_
    intro ht
    subst t
    exact hz (j+1) hj x
  have hEq (j : ℕ) (hj : j < d) :
      (fun z : ℝ × ℝ => iteratedDeriv j (fun y => stationCellZeroTime b g (y,z.2)) z.1) =
        stationCellZeroTime b (D j) := by
    induction j with
    | zero => simp only [iteratedDeriv_zero, D]
    | succ j ih =>
      funext z
      have hSlice :
          iteratedDeriv j (fun y => stationCellZeroTime b g (y,z.2)) =
            fun t => stationCellZeroTime b (D j) (t,z.2) :=
        funext fun t => congrFun (ih (Nat.lt_of_succ_lt hj)) (t,z.2)
      rw [iteratedDeriv_succ, hSlice]
      exact (hStep j hj z.2 z.1).deriv
  intro j hj G
  have hG : G = stationCellZeroTime b (D j) := hEq j hj
  have hContinuous : Continuous (stationCellZeroTime b (D j)) := by
    refine Continuous.if (fun z hzBoundary => ?_) (timeJet_contDiff hg j).continuous continuous_const
    have he : z.1 = b := frontier_lt_subset_eq continuous_fst continuous_const hzBoundary
    change iteratedDeriv j (fun t => g (t,z.2)) z.1 = 0
    rw [he]
    exact hz j hj z.2
  have hSupport : tsupport (stationCellZeroTime b (D j)) ⊆ tsupport g ∩ {z | z.1 ≤ b} := by
    refine closure_minimal (fun z hzSupport => ?_)
      ((isClosed_tsupport g).inter (isClosed_le continuous_fst continuous_const))
    by_cases htz : z.1 < b
    · refine ⟨?_, htz.le⟩
      by_contra hOutside
      have hZero : g =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hOutside
      have hSlice : (fun t => g (t,z.2)) =ᶠ[𝓝 z.1] (fun _ => 0) :=
        hZero.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt.tendsto :
          Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 z))
      exact hzSupport (by
        simpa [stationCellZeroTime, D, htz, iteratedDeriv_const] using hSlice.iteratedDeriv_eq j)
    · exact (hzSupport (ite_eq_right htz)).elim
  have hCompact : HasCompactSupport (stationCellZeroTime b (D j)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hSupport.trans inter_subset_left)
  rw [hG]
  refine ⟨rfl, hContinuous, hSupport, hCompact,
    hContinuous.memLp_of_hasCompactSupport hCompact, ?_⟩
  intro hNext x t
  rw [show iteratedDeriv (j+1) (fun y => stationCellZeroTime b g (y,x)) t =
    stationCellZeroTime b (D (j+1)) (t,x) from congrFun (hEq (j+1) hNext) (t,x)]
  exact hStep j hNext x t


end QG.Scalar.Measurements.Stations
