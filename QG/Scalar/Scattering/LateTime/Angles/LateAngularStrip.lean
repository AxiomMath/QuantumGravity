import QG.Scalar.Scattering.LateTime.Groups.LateGroupStrip

/-! Angular slopes of disjoint groups near a fixed pair of directions. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private lateGroup_measurable_direction lateGroup_update_mem lateGroup_update_notMem
  lateGroup_norm_le from QG.Scalar.Scattering.LateTime.Groups.LateGroupStrip

def lateAngularSlope {n : ℕ} (B D : Finset (Fin n)) (i j : Fin n) (k : Shell n) : ℝ :=
  let a := unitDirection (k i) - unitDirection (k j)
  let g := unitDirection (lateGroupVector B k) - unitDirection (lateGroupVector D k)
  ⟪g,lateTangent a g⟫_ℝ

private theorem lateAngularSlope_measurable {n : ℕ} (B D : Finset (Fin n)) (i j : Fin n) :
    Measurable (lateAngularSlope B D i j) := by
  let a (k : Shell n) := unitDirection (k i) - unitDirection (k j)
  let g (k : Shell n) :=
    unitDirection (lateGroupVector B k) - unitDirection (lateGroupVector D k)
  have ha : Measurable a := by
    simpa only [a, Pi.sub_def, lateGroupVector, Finset.sum_singleton] using
      (lateGroup_measurable_direction {i}).sub (lateGroup_measurable_direction {j})
  have hg : Measurable g :=
    (lateGroup_measurable_direction B).sub (lateGroup_measurable_direction D)
  have hInner : Measurable (fun k => ⟪a k,g k⟫_ℝ) := ha.inner hg
  have hT : Measurable (fun k => lateTangent (a k) (g k)) := by
    unfold lateTangent
    exact ((ha.norm.pow_const 2).smul hg).sub (hInner.smul ha)
  exact hg.inner hT

theorem late_angular_strip (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (B D : Finset (Fin n)) (i j : Fin n),
      Disjoint B D → i ∈ B → j ∈ D → 2 ≤ B.card → ∀ η ∈ Ioc (0:ℝ) 1,
      (volume : Measure (Shell n)) {k | ‖k‖ ≤ 1 ∧ LateGroupRegular η k ∧
        lateAngularSlope B D i j k ≤ η^4} ≤ ENNReal.ofReal (C*η) := by
  obtain ⟨V, hV, hslice⟩ := late_group_slice n
  obtain ⟨A, hA, hstrip⟩ := late_tangent_strip
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hU : 0 ≤ A*R^3 := mul_nonneg hA.le (pow_nonneg hR.le _)
  refine ⟨V*(A*R^3), mul_nonneg hV hU, ?_⟩
  intro B D i j hBD hi hj hcard η hη
  have hExtra : (B.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi]
    omega)
  obtain ⟨h, hh⟩ := hExtra
  have hhB : h ∈ B := Finset.mem_of_mem_erase hh
  have hhD : h ∉ D := Finset.disjoint_left.mp hBD hhB
  have hih : i ≠ h := (Finset.ne_of_mem_erase hh).symm
  have hjh : j ≠ h := fun e => hhD (by simpa only [e] using hj)
  have hij : i ≠ j := fun e => (Finset.disjoint_left.mp hBD hi) (by simpa only [e] using hj)
  have hSingleton : Disjoint ({i} : Finset (Fin n)) {j} := by simpa using hij
  let S : Set (Shell n) := {k | ‖k‖ ≤ 1 ∧ LateGroupRegular η k ∧
    lateAngularSlope B D i j k ≤ η^4}
  have hS : MeasurableSet S := (measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_lateGroupRegular η n).inter
      (measurableSet_le (lateAngularSlope_measurable B D i j) measurable_const))
  change (volume : Measure (Shell n)) S ≤ _
  rw [mul_assoc]
  refine hslice h S ((A*R^3)*η) hS (mul_nonneg hU hη.1.le) (fun _ hk => hk.1) ?_
  intro k
  let M : Set Space3 := {w | Function.update k h w ∈ S}
  let a := unitDirection (k i) - unitDirection (k j)
  let b := unitDirection (lateGroupVector D k)
  let q : Space3 := ∑ j ∈ B.erase h, k j
  have hpair (w : Space3) (hw : w ∈ M) : η ≤ ‖a‖ := by
    have hp := hw.2.1.2 {i} {j} (Finset.singleton_nonempty i) (Finset.singleton_nonempty j) hSingleton
    simpa only [lateGroupVector, Finset.sum_singleton, Function.update_of_ne hih,
      Function.update_of_ne hjh, a] using hp
  change (volume : Measure Space3) M ≤ _
  by_cases hM : M.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hM
    have ha : a ≠ 0 := norm_pos_iff.mp (hη.1.trans_le (hpair w₀ hw₀))
    refine (measure_mono ?_).trans (hstrip a b q ha R hR η hη.1.le)
    intro w hw
    have hBw := lateGroup_update_mem B hhB k w
    refine ⟨?_, ?_⟩
    · rw [← hBw]
      exact lateGroup_norm_le B hw.1
    have hSlope : let g := unitDirection (w+q) - b
        ⟪g,lateTangent a g⟫_ℝ ≤ η^4 := by
      simpa only [lateAngularSlope, Function.update_of_ne hih, Function.update_of_ne hjh,
        hBw, lateGroup_update_notMem D hhD k w, a, b, q] using hw.2.2
    exact hSlope.trans (calc
      η^4 = η^2 * η^2 := by ring
      _ ≤ ‖a‖^2 * η^2 := mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ hη.1.le (norm_nonneg _)).mpr (hpair w hw)) (sq_nonneg _))
  · rw [Set.not_nonempty_iff_eq_empty.mp hM, measure_empty]
    exact zero_le

end QG.Scalar.Scattering
