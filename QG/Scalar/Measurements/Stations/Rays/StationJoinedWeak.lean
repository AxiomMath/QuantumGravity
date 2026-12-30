import QG.Scalar.Measurements.Stations.Rays.StationCutWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutCollar

/-! Compact tests in either component separate the joined cut. -/

noncomputable section

open QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {b : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

def StationInsideTest {hb : 0 < b} {a : Bool} (z : StationCutInside hb a S P) : Prop :=
  ∃ i, StationCutTest b (order a (stationCutIndex i)) (z.val i) ∧ ∀ j, j ≠ i → z.val j = 0

def StationJoinedTest {hb : 0 < b} {a : Bool} (z : StationCutJoined hb a S P) : Prop :=
  (StationInsideTest z.val.1 ∧ z.val.2 = 0) ∨ (z.val.1 = 0 ∧ StationInsideTest z.val.2)

private theorem cutMode_form_zero_right (u : StationCutMode b) : u.form 0 = 0 := by
  simp only [StationCutMode.form, PiLp.zero_apply, inner_zero_left, sub_self, mul_zero]

private theorem cutList_form_zero_right (u : StationCutList b S P) : u.form 0 = 0 := by
  simp only [StationCutList.form, PiLp.zero_apply, cutMode_form_zero_right, Finset.sum_const_zero]

private theorem stationInsideWeak {hb : 0 < b} {a : Bool} (z : StationCutInside hb a S P)
    (h : ∀ w : StationCutInside hb a S P, StationInsideTest w → (∀ j, stationCutRim b (w.val j) = 0) →
      z.val.form w.val = 0) : z = 0 := by
  classical
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change z.val i = 0
  refine stationCutWeak hb (order a (stationCutIndex i))
    ((stationCutProduct_mem hb a z.val).1 z.property i) ?_
  intro u hu
  obtain ⟨huMem, huRim⟩ := hu.valid hb (order a (stationCutIndex i))
  let V : StationCutList b S P := WithLp.toLp 2 fun j => if j = i then u else 0
  have hAt : V i = u := by
    change (if i = i then u else 0) = u
    exact ite_eq_left rfl
  have hOff (j : StationCutSlot S P) (hj : j ≠ i) : V j = 0 := by
    change (if j = i then u else 0) = 0
    exact ite_eq_right hj
  have hV : V ∈ stationCutProduct hb a S P := by
    apply (stationCutProduct_mem hb a V).2
    intro j
    by_cases hj : j = i
    · subst j
      rw [hAt]
      exact huMem
    · rw [hOff j hj]
      exact Submodule.zero_mem _
  have hRim (j : StationCutSlot S P) : stationCutRim b (V j) = 0 := by
    by_cases hj : j = i
    · subst j
      rwa [hAt]
    · rw [hOff j hj, map_zero]
  let w : StationCutInside hb a S P := ⟨V, hV⟩
  have hw : StationInsideTest w := by
    refine ⟨i, ?_, hOff⟩
    change StationCutTest b (order a (stationCutIndex i)) (V i)
    rwa [hAt]
  have hPair : z.val.form V = 0 := h w hw hRim
  have hForm : z.val.form V = (z.val i).form u := by
    unfold StationCutList.form
    rw [Finset.sum_eq_single i]
    · rw [hAt]
    · intro j _ hj
      rw [hOff j hj, cutMode_form_zero_right]
    · simp
  exact hForm.symm.trans hPair

theorem stationJoinedWeak {hb : 0 < b} {a : Bool} {z : StationCutJoined hb a S P}
    (h : ∀ w, StationJoinedTest w → stationJoinedForm z w = 0) : z = 0 := by
  have hInside : z.val.1 = 0 := by
    apply stationInsideWeak
    intro w hw hRim
    have hMem : (w, 0) ∈ stationCutCollar hb a S P := by
      apply (stationCutCollar_mem hb a _).2
      intro j
      change stationCutRim b (w.val j) = stationCutRim 1 ((0 : StationCutList 1 S P) j)
      rw [PiLp.zero_apply, map_zero]
      exact hRim j
    let v : StationCutJoined hb a S P := ⟨(w, 0), hMem⟩
    have hv := h v (Or.inl ⟨hw, rfl⟩)
    change z.val.1.val.form w.val + z.val.2.val.form 0 = 0 at hv
    simpa only [cutList_form_zero_right, add_zero] using hv
  have hCollar : z.val.2 = 0 := by
    apply stationInsideWeak
    intro w hw hRim
    have hMem : (0, w) ∈ stationCutCollar hb a S P := by
      apply (stationCutCollar_mem hb a _).2
      intro j
      change stationCutRim b ((0 : StationCutList b S P) j) = stationCutRim 1 (w.val j)
      rw [PiLp.zero_apply, map_zero]
      exact (hRim j).symm
    let v : StationCutJoined hb a S P := ⟨(0, w), hMem⟩
    have hv := h v (Or.inr ⟨rfl, hw⟩)
    change z.val.1.val.form 0 + z.val.2.val.form w.val = 0 at hv
    simpa only [cutList_form_zero_right, zero_add] using hv
  exact Subtype.ext (Prod.ext hInside hCollar)

end QG.Scalar.Measurements.Stations
