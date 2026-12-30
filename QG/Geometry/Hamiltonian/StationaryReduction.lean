import QG.Geometry.Hamiltonian.CompactVariation

/-! A single weighted reduction for the ADM equations, gauge
preservation and stationarity of the first-derivative action. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants}

/-- The same ball is used for competitors to the ADM solve and
for joint auxiliary variations before the equations are imposed. -/
structure StationaryOn (D : CommonReduction c) : Prop extends OnGraph D where
  small (y : ttData) : ‖y‖ < D.radius →
    let a := solvedAuxiliary c y.val
    fourSum a.1 + fourSum a.2 < D.ball
  independent (y : ttData) : ‖y‖ < D.radius →
    ∀ a, ‖a‖ < D.ball → AuxiliaryAt c y.val a

theorem auxiliary_norm (a : Unknown 5 × Unknown 5) :
    ‖a‖ ≤ fourSum a.1 + fourSum a.2 := by
  rw [Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg a.2))
    (le_add_of_nonneg_left (norm_nonneg a.1))).trans
      (add_le_add (norm_le_fourSum a.1) (norm_le_fourSum a.2))

private theorem solved_small (c : Constants) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ Z : FreeData 5 in 𝓝 0,
      let a := solvedAuxiliary c Z
      fourSum a.1 + fourSum a.2 < ρ := by
  let S := einsteinGerm c 5
  let M := einsteinGauge c 5
  let K := 4 * orderCount 8
  have h : ContinuousAt (fun Z => K * ‖S.solve Z‖ + K * ‖M.correction Z‖) 0 :=
    (continuousAt_const.mul S.analytic.continuousAt.norm).add
      (continuousAt_const.mul M.correction_analytic.continuousAt.norm)
  have h₀ : K * ‖S.solve 0‖ + K * ‖M.correction 0‖ < ρ := by
    simpa only [S.origin, M.correction_zero, norm_zero, mul_zero, add_zero] using hρ
  exact (h.tendsto.eventually_lt_const h₀).mono fun Z hz =>
    (add_le_add (fourSum_le (S.solve Z)) (fourSum_le (M.correction Z))).trans_lt hz

theorem stationary_reduction (c : Constants) : ∃ D : CommonReduction c, StationaryOn D := by
  obtain ⟨D,H⟩ := reduction c
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (auxiliary_near c)
  let ρ := min D.ball δ
  have hρ : 0 < ρ := lt_min D.positive.2.1 hδ
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp (solved_small c hρ)
  let r := min D.radius (min δ ε)
  have hr : r ≤ D.radius := min_le_left _ _
  have hw (Z : FreeData 5) (hz : ‖Z‖ < r) :
      fourSum (solvedAuxiliary c Z).1 + fourSum (solvedAuxiliary c Z).2 < ρ :=
    hs (y := Z) (by rw [dist_zero_right]; exact (lt_min_iff.mp (lt_min_iff.mp hz).2).2)
  have hp (Z : FreeData 5) (hz : ‖Z‖ < r) : fourSum ((einsteinGerm c 5).solve Z) < ρ :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      ((norm_nonneg _).trans (norm_le_fourSum (solvedAuxiliary c Z).2))) (hw Z hz)
  let B : CommonReduction c :=
    { D with
      radius := r
      ball := ρ
      positive := ⟨lt_min D.positive.1 (lt_min hδ hε), hρ, D.positive.2.2⟩
      included := hr.trans D.included
      small := hp
      constraints := fun Z hz ht w hu =>
        D.constraints Z (hz.trans_le hr) ht w (hu.trans_le (min_le_left _ _))
      reduced := fun Z hz ht => by
        have R := D.reduced Z (hz.trans_le hr) ht
        exact { R with
          small := (norm_le_fourSum _).trans_lt (hp Z hz)
          unique := fun w hu => R.unique w (hu.trans_le (min_le_left _ _)) } }
  have hb : OnGraph B :=
    ⟨fun y hy => H.fixed y (hy.trans_le hr), fun Z hz => H.velocity Z (hz.trans_le hr),
      fun y hy => H.comparison y (hy.trans_le hr)⟩
  refine ⟨B, hb, fun y => hw y.val, fun y hy a ha => h (y := (y,a)) ?_⟩
  apply (dist_zero_right (y.val,a)).trans_lt
  rw [Prod.norm_def]
  exact max_lt (lt_min_iff.mp (lt_min_iff.mp hy).2).1 (ha.trans_le (min_le_right _ _))

namespace StationaryOn

variable {D : CommonReduction c} (H : StationaryOn D) {y : ttData} (hy : ‖y‖ < D.radius)
include H hy

theorem at_solution : AuxiliaryAt c y.val (solvedAuxiliary c y.val) :=
  H.independent y hy _ ((auxiliary_norm _).trans_lt (H.small y hy))

theorem solved :
    let a := solvedAuxiliary c y.val
    let f := auxiliaryAction c y.val
    AnalyticAt ℝ f a ∧ HasFDerivAt f (0 : Unknown 5 × Unknown 5 →L[ℝ] ℝ) a ∧
      f a = adm c (readPotential a.1) := by
  have h := H.at_solution hy
  have R := D.reduced y.val hy ((ttData_iff _).mp y.property)
  exact ⟨h.analyticAt, h.critical (fun x => (R.constraints x).2) ((R.preserves _).mpr rfl),
    (H.weighted_action y hy).2⟩

theorem unique {a : Unknown 5 × Unknown 5} (ha : ‖a‖ < D.ball) :
    CompactVariations (auxiliaryAction c y.val) a ↔ a = solvedAuxiliary c y.val := by
  constructor
  · intro hv
    obtain ⟨he, hg⟩ := (H.independent y hy a ha).equations hv
    have ht := (ttData_iff _).mp y.property
    have R := D.reduced y.val hy ht
    have hp := (norm_fst_le a).trans_lt ha
    have hu := R.unique a.1 hp ((D.constraints y.val hy ht a.1 hp).mpr he)
    rw [hu] at hg
    exact Prod.ext hu ((R.preserves a.2).mp hg)
  · rintro rfl
    exact compact_of_critical (H.solved hy).2.1

theorem critical_iff {a : Unknown 5 × Unknown 5} (ha : ‖a‖ < D.ball) :
    HasFDerivAt (auxiliaryAction c y.val) (0 : Unknown 5 × Unknown 5 →L[ℝ] ℝ) a ↔
      a = solvedAuxiliary c y.val :=
  (H.independent y hy a ha).compact_iff.symm.trans (H.unique hy ha)

end StationaryOn
end QG.Geometry.Hamiltonian
