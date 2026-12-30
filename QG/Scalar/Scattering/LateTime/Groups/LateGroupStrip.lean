import QG.Scalar.Scattering.LateTime.Groups.LateGroupRate
import QG.Scalar.Scattering.LateTime.Angles.LatePairStrip

/-! Exceptional grouped radii and relative velocities in the Cartesian unit box. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- A uniform bound on one-coordinate slices lifts to the volume of the
supported set. The constant is the volume of the spectators' unit box. -/
theorem late_group_slice (n : ℕ) : ∃ V ≥ (0 : ℝ),
    ∀ (i : Fin n) (S : Set (Shell n)) (D : ℝ), MeasurableSet S → 0 ≤ D →
      (∀ k ∈ S, ‖k‖ ≤ 1) →
      (∀ k : Shell n, (volume : Measure Space3) {w | Function.update k i w ∈ S}
        ≤ ENNReal.ofReal D) →
      (volume : Measure (Shell n)) S ≤ ENNReal.ofReal (V * D) := by
  cases n with
  | zero =>
    exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  | succ n =>
    let B := Metric.closedBall (0 : Shell n) 1
    let ν : Measure (Shell n) := volume
    let μ : Measure Space3 := volume
    have hB : MeasurableSet B := measurableSet_closedBall
    have hBfinite : ν B ≠ ⊤ := measure_closedBall_lt_top.ne
    refine ⟨(ν B).toReal, ENNReal.toReal_nonneg, ?_⟩
    intro i S D hS hD hbox hslice
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) i).symm
    have he : MeasurePreserving e (μ.prod ν) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space3) i).symm _
    have he_def (w : Space3) (u : Shell n) : e (w,u) = i.insertNth w u := rfl
    calc
      (volume : Measure (Shell (n+1))) S = (μ.prod ν) (e ⁻¹' S) :=
        (he.measure_preimage hS.nullMeasurableSet).symm
      _ = ∫⁻ u, μ ((fun w => (w,u)) ⁻¹' (e ⁻¹' S)) ∂ν :=
        Measure.prod_apply_symm (e.measurable hS)
      _ ≤ ∫⁻ u, B.indicator (fun _ => ENNReal.ofReal D) u ∂ν := by
        apply lintegral_mono
        intro u
        change μ ((fun w => (w,u)) ⁻¹' (e ⁻¹' S)) ≤
          B.indicator (fun _ => ENNReal.ofReal D) u
        by_cases hu : u ∈ B
        · rw [indicator_of_mem hu]
          have hupdate (w : Space3) : Function.update (e (0,u)) i w = e (w,u) := by
            simp only [he_def, Fin.update_insertNth]
          change (volume : Measure Space3) {w | e (w,u) ∈ S} ≤ ENNReal.ofReal D
          simpa only [hupdate] using hslice (e (0,u))
        · rw [indicator_of_notMem hu]
          have hempty : (fun w : Space3 => (w,u)) ⁻¹' (e ⁻¹' S) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro w hw
            have hk : ‖e (w,u)‖ ≤ 1 := hbox _ hw
            apply hu
            refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
            intro j
            have hj := (norm_le_pi_norm (e (w,u)) (i.succAbove j)).trans hk
            simpa only [he_def, Fin.insertNth_apply_succAbove] using hj
          rw [hempty, measure_empty]
      _ = ENNReal.ofReal ((ν B).toReal * D) := by
        rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ,
          mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBfinite]

private abbrev NonemptyGroup (n : ℕ) := {B : Finset (Fin n) // B.Nonempty}

private abbrev DisjointGroups (n : ℕ) :=
  {P : Finset (Fin n) × Finset (Fin n) // P.1.Nonempty ∧ P.2.Nonempty ∧ Disjoint P.1 P.2}

private theorem lateGroup_measurable_vector {n : ℕ} (B : Finset (Fin n)) :
    Measurable (lateGroupVector B) :=
  Finset.measurable_sum _ fun j _ => measurable_pi_apply j

private theorem lateGroup_measurable_direction {n : ℕ} (B : Finset (Fin n)) :
    Measurable (fun k => unitDirection (lateGroupVector B k)) := by
  have h := lateGroup_measurable_vector B
  exact h.norm.inv.smul h

theorem measurableSet_lateGroupRegular (η : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | LateGroupRegular η k} := by
  have hL : MeasurableSet (⋂ B : NonemptyGroup n, {k | η ≤ ‖lateGroupVector B.1 k‖}) :=
    MeasurableSet.iInter fun B => measurableSet_le measurable_const (lateGroup_measurable_vector B.1).norm
  have hG : MeasurableSet (⋂ P : DisjointGroups n, {k | η ≤
      ‖unitDirection (lateGroupVector P.1.1 k) - unitDirection (lateGroupVector P.1.2 k)‖}) :=
    MeasurableSet.iInter fun P => measurableSet_le measurable_const
      ((lateGroup_measurable_direction P.1.1).sub (lateGroup_measurable_direction P.1.2)).norm
  convert hL.inter hG using 1
  ext k
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hL', hG'⟩
    exact ⟨fun B => hL' B.1 B.2, fun P => hG' P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2⟩
  · rintro ⟨hL', hG'⟩
    exact ⟨fun B hB => hL' ⟨B, hB⟩,
      fun B C hB hC hBC => hG' ⟨(B, C), hB, hC, hBC⟩⟩

private theorem lateGroup_update_mem {n : ℕ} (B : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ B) (k : Shell n) (w : Space3) :
    lateGroupVector B (Function.update k i w) = w + ∑ j ∈ B.erase i, k j := by
  rw [lateGroupVector, ← Finset.sum_erase_add B _ hi, Function.update_self, add_comm]
  exact congrArg (w + ·) (Finset.sum_congr rfl fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase hj) w k)

private theorem lateGroup_update_notMem {n : ℕ} (B : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ B) (k : Shell n) (w : Space3) :
    lateGroupVector B (Function.update k i w) = lateGroupVector B k := by
  unfold lateGroupVector
  have hji (j : Fin n) (hj : j ∈ B) : j ≠ i := fun heq => hi (heq ▸ hj)
  exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (hji j hj) w k

private theorem lateGroup_norm_le {n : ℕ} (B : Finset (Fin n)) {k : Shell n}
    (hk : ‖k‖ ≤ 1) : ‖lateGroupVector B k‖ ≤ (n : ℝ) + 1 := by
  have hcard : B.card ≤ n := by simpa using (Finset.card_le_univ B)
  calc
    _ ≤ ∑ _j ∈ B, (1 : ℝ) :=
      norm_sum_le_of_le _ fun j _ => (norm_le_pi_norm k j).trans hk
    _ = B.card := by simp
    _ ≤ (n : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one

private theorem lateGroup_small_slice {n : ℕ} (B : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ B) (k : Shell n) {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1) :
    (volume : Measure Space3) {w | ‖lateGroupVector B (Function.update k i w)‖ ≤ η}
      ≤ ENNReal.ofReal ((Real.pi * 4 / 3) * η) := by
  let q : Space3 := ∑ j ∈ B.erase i, k j
  have hball : {w | ‖lateGroupVector B (Function.update k i w)‖ ≤ η} =
      (fun w : Space3 => w + q) ⁻¹' Metric.closedBall (0 : Space3) η := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage, mem_closedBall_zero_iff, lateGroup_update_mem B hi, q]
  rw [hball, (measurePreserving_add_right (volume : Measure Space3) q).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow hη.1.le, ← ENNReal.ofReal_mul (pow_nonneg hη.1.le _), mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hη.1.le hη.2 (by decide : 3 ≠ 0)) (by positivity))

private theorem lateGroup_union_bound {n : ℕ} {ι : Type} [Fintype ι]
    (S : ι → Set (Shell n)) {K η : ℝ}
    (hS : ∀ b, (volume : Measure (Shell n)) (S b) ≤ ENNReal.ofReal (K * η)) :
    (volume : Measure (Shell n)) (⋃ b, S b)
      ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * K * η) := by
  calc
    _ ≤ ∑' b, (volume : Measure (Shell n)) (S b) := measure_iUnion_le _
    _ ≤ ∑' _b : ι, ENNReal.ofReal (K * η) := ENNReal.tsum_le_tsum hS
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- On the unit box the union of small grouped radii and nearly equal
disjoint-group directions has at most linear volume in the threshold. -/
theorem late_group_strip (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    (volume : Measure (Shell n)) {k | ‖k‖ ≤ 1 ∧ ¬ LateGroupRegular η k}
      ≤ ENNReal.ofReal (C * η) := by
  classical
  obtain ⟨V, hV, hslice⟩ := late_group_slice n
  obtain ⟨A, hA, hstrip⟩ := late_velocity_strip
  let D := Real.pi * 4 / 3
  let R : ℝ := (n : ℝ) + 1
  let U := A * R ^ 3
  let M := (Fintype.card (NonemptyGroup n) : ℝ) * (V * D)
  let P := (Fintype.card (DisjointGroups n) : ℝ) * (V * U)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : 0 ≤ U := mul_nonneg hA.le (pow_nonneg hR.le _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨M + P, add_nonneg hM hP, ?_⟩
  intro η hη
  let vol : Measure (Shell n) := volume
  let L (B : NonemptyGroup n) : Set (Shell n) := {k | ‖k‖ ≤ 1 ∧ ‖lateGroupVector B.1 k‖ ≤ η}
  let G (Q : DisjointGroups n) : Set (Shell n) := {k | ‖k‖ ≤ 1 ∧
    ‖unitDirection (lateGroupVector Q.1.1 k) - unitDirection (lateGroupVector Q.1.2 k)‖ ≤ η}
  have hbox : MeasurableSet {k : Shell n | ‖k‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  have hL (B : NonemptyGroup n) : vol (L B) ≤ ENNReal.ofReal ((V * D) * η) := by
    obtain ⟨i, hi⟩ := B.2
    rw [mul_assoc]
    refine hslice i (L B) (D * η)
      (hbox.inter (measurableSet_le (lateGroup_measurable_vector B.1).norm measurable_const))
      (mul_nonneg hD hη.1.le) (fun _ hk => hk.1) fun k => ?_
    exact (measure_mono fun _ hw => hw.2).trans (lateGroup_small_slice B.1 hi k hη)
  have hG (Q : DisjointGroups n) : vol (G Q) ≤ ENNReal.ofReal ((V * U) * η) := by
    obtain ⟨i, hi⟩ := Q.2.1
    have hi' : i ∉ Q.1.2 := Finset.disjoint_left.mp Q.2.2.2 hi
    rw [mul_assoc]
    refine hslice i (G Q) (U * η) (hbox.inter (measurableSet_le
      ((lateGroup_measurable_direction Q.1.1).sub (lateGroup_measurable_direction Q.1.2)).norm
      measurable_const)) (mul_nonneg hU hη.1.le) (fun _ hk => hk.1) fun k => ?_
    let q : Space3 := ∑ j ∈ Q.1.1.erase i, k j
    let b := unitDirection (lateGroupVector Q.1.2 k)
    refine (measure_mono ?_).trans (hstrip b q R hR η hη.1.le)
    intro w hw
    change ‖w + q‖ ≤ R ∧ ‖unitDirection (w + q) - b‖ ≤ η
    have hBw : lateGroupVector Q.1.1 (Function.update k i w) = w + q :=
      lateGroup_update_mem Q.1.1 hi k w
    rw [← hBw]
    exact ⟨lateGroup_norm_le Q.1.1 hw.1, by
      simpa only [b, lateGroup_update_notMem Q.1.2 hi' k w] using hw.2⟩
  have hcover : {k : Shell n | ‖k‖ ≤ 1 ∧ ¬ LateGroupRegular η k} ⊆ (⋃ B, L B) ∪ (⋃ Q, G Q) := by
    rintro k ⟨hk, hbad⟩
    by_cases hsmall : ∃ B : NonemptyGroup n, ‖lateGroupVector B.1 k‖ < η
    · obtain ⟨B, hB⟩ := hsmall
      exact Or.inl (mem_iUnion.mpr ⟨B, hk, hB.le⟩)
    · right
      apply mem_iUnion.mpr
      by_contra hno
      apply hbad
      refine ⟨fun B hB => le_of_not_gt (fun h => hsmall ⟨⟨B, hB⟩, h⟩), ?_⟩
      intro B C hB hC hBC
      exact le_of_not_gt fun h => hno ⟨⟨(B, C), hB, hC, hBC⟩, hk, h.le⟩
  calc
    _ ≤ vol ((⋃ B, L B) ∪ (⋃ Q, G Q)) := measure_mono hcover
    _ ≤ vol (⋃ B, L B) + vol (⋃ Q, G Q) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (M * η) + ENNReal.ofReal (P * η) :=
      add_le_add (lateGroup_union_bound L hL)
        (lateGroup_union_bound G hG)
    _ = _ := by rw [add_mul, ENNReal.ofReal_add (mul_nonneg hM hη.1.le) (mul_nonneg hP hη.1.le)]

end QG.Scalar.Scattering
