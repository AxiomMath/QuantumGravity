import QG.Scalar.Fields.Returns.Laws.ClosingConcatenation

/-! The first canonical variation across one kick and signed wait. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private followFree followFree_eq_dated followFree_append followFree_smooth flight_zero_vector
  from QG.Scalar.Fields.Returns.Laws.ClosingConcatenation

set_option autoImplicit false

/-- The first variation of the next prefix is the current variation plus
the new kick, propagated through that kick's signed wait. -/
theorem response_free_deriv_step {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History) {i : ℕ} (hi : i < d.length) :
    let E := fun (k : ℕ) (u : ℝ) => coordinates 0 (Canonical.follow e (scaled u (d.take k)))
    deriv (E (i + 1)) 0 =
      phaseFreeFlight (waitTime d i) (deriv (E i) 0 + coordinates 0 (energyData c d[i].1)) := by
  intro E
  let F (D : History) := followFree (energyData c) D 0
  have hX (D : History) : X 2 (F D) := followFree_smooth c D (x_zero 2)
  have hLower {y : Amp} (hy : X 2 y) :
      coordinates 0 y = (scaleBase.comp scaleBase) (coordinates 2 y) :=
    (coordinates_lower (m := 0) (lower_X (by decide : 1 ≤ 2) hy).1).trans
      (congrArg scaleBase (coordinates_lower (m := 1) hy))
  have hDeriv (k : ℕ) : deriv (E k) 0 = coordinates 0 (F (d.take k)) := by
    have hFirst := scaled_history_first_variation e (d.take k)
    have hFree : F (d.take k) =
        (((dated (d.take k)).map (fun a => freeFlight a.2 (energyData c a.1))).sum) := by
      simp only [F, followFree_eq_dated, flight_zero_vector, zero_add]
    rw [← hFree] at hFirst
    obtain ⟨ε, hε, _, hSmooth, _⟩ := scaled_history_smooth e (d.take k)
    have hd := (scaleBase.comp scaleBase).hasFDerivAt.comp_hasDerivAt 0 hFirst
    rw [← hLower (hX (d.take k))] at hd
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℝ) hε)] with u hu
    exact hLower (hSmooth.1 u hu 2)
  have hWait : waitTime d i = d[i].2 := by simp [waitTime, hi]
  have hStep : F (d.take (i + 1)) =
      freeFlight (waitTime d i) (F (d.take i) + energyData c d[i].1) := by
    unfold F
    rw [List.take_succ_eq_append_getElem hi, followFree_append, hWait]
    rfl
  have hPrefix : X 0 (F (d.take i)) := (lower_X (by decide : 0 ≤ 2) (hX _)).1
  have hKick : X 0 (energyData c d[i].1) := Canonical.CarrierLabels.smoothLabels c d[i].1 0
  rw [hDeriv (i + 1), hDeriv i, hStep, ← coordinates_add hPrefix hKick,
    phaseFreeFlight_coordinates _ (x_add hPrefix hKick)]

end QG.Scalar.Fields
