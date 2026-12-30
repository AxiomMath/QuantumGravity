import QG.Scalar.Scattering.LateTime.Angles.LateCutWeight
import QG.Scalar.Scattering.LateTime.Angles.LateConeArea
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise cutoff bounds for the regularized weighted marks. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private lateCut_angular_norm from QG.Scalar.Scattering.LateTime.Angles.LateCutWeight
open private lateHardChord lateHard_minimum_bounds lateHard_distance_eq from QG.Scalar.Scattering.LateTime.Groups.LateHardMinimum
open private rest_dilate unitDirection_dilate from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

private theorem measurable_lateCut_originalCone (η : ℝ) (a : Fin 3) :
    Measurable (fun z : Shell 2 × Shell 3 => lateOriginalCone η z.1 z.2 a) := by
  let n (z : Shell 2 × Shell 3) := unitDirection (z.1 0)
  let l (z : Shell 2 × Shell 3) := unitDirection (z.2 a)
  let v (z : Shell 2 × Shell 3) :=
    unitDirection (rest (((total z.1).1, 0)-nullVec (z.2 a)) (nullVec (z.2 (a+1)))).2
  have hn : Measurable n := by unfold n unitDirection; fun_prop
  have hl : Measurable l := by unfold l unitDirection; fun_prop
  have hv : Measurable v := by
    unfold v unitDirection rest boostTo invariantMass minkowski nullVec total
    dsimp only
    fun_prop
  have hstep := (step_smooth 1).continuous.measurable
  exact (hstep.comp ((measurable_const.sub ((hn.inner hl).pow_const 2)).div_const η)).mul
    (hstep.comp ((measurable_const.sub ((hv.inner hl).pow_const 2)).div_const η))

/-- The regularized slot weight is measurable on the ambient pair of shells. -/
theorem measurable_lateCutWeight (η : ℝ) (k : ℕ) (o : Bool) (a : Fin 3) :
    Measurable (fun z : Shell 2 × Shell 3 => lateCutWeight η k o z.1 z.2 a) := by
  have h := (canonicalActiveBands.smooth k 1).continuous.measurable
  cases o
  · exact h.comp (measurable_lateHardMinimum η a)
  · exact (h.comp (measurable_lowerClock_originalDistance a)).mul
      (measurable_lateCut_originalCone η a)

private theorem lateCut_cone_mem (η : ℝ) (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    lateOriginalCone η p q a ∈ Icc (0 : ℝ) 1 := by
  unfold lateOriginalCone
  dsimp only
  unfold step
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private theorem lateCut_scaled_total (p : Shell 2) {m : ℝ} (hm : 0 < m)
    (hp : total p = (1,0)) : total (m • p) = (m,0) := by
  rw [total_smul m hm.le, hp]
  simp

private theorem lateCut_originalCone_dilate (η : ℝ) (p : Shell 2) (q : Shell 3)
    {m : ℝ} (hm : 0 < m) (hp : total p = (1,0)) (a : Fin 3) :
    lateOriginalCone η (m • p) (m • q) a = lateOriginalCone η p q a := by
  have hP : ((m,0) : Four) - m • nullVec (q a) = m • (((1,0) : Four) - nullVec (q a)) := by
    rw [smul_sub]
    simp
  simp only [lateOriginalCone, lateCut_scaled_total p hm hp, hp, Pi.smul_apply,
    unitDirection_dilate hm, hP, nullVec_smul_nonneg hm.le, rest_dilate hm, Prod.smul_snd]

private theorem lateCut_originalCone_eq_one {η : ℝ} (hη : 0 < η)
    {p : Shell 2} {q : Shell 3} (hp : total p = (1,0)) {a : Fin 3}
    (ha : (p,q) ∉ lateConeBad η a) : lateOriginalCone η p q a = 1 := by
  let l := unitDirection (q a)
  let n := unitDirection (p 0)
  let v := unitDirection (rest (((1,0) : Four)-nullVec (q a)) (nullVec (q (a+1)))).2
  change ¬ (1 - ⟪n,l⟫_ℝ^2 < 2*η ∨ 1 - ⟪v,l⟫_ℝ^2 < 2*η) at ha
  obtain ⟨hn,hv⟩ := not_or.mp ha
  have hN := step_one _ ((le_div_iff₀ hη).mpr (le_of_not_gt hn))
  have hV := step_one _ ((le_div_iff₀ hη).mpr (le_of_not_gt hv))
  simp only [lateOriginalCone, hp]
  change step ((1-⟪n,l⟫_ℝ^2)/η) * step ((1-⟪v,l⟫_ℝ^2)/η) = _
  rw [hN, hV, one_mul]

private theorem lateCut_hard_error {η m : ℝ} (hη : 0 ≤ η) (hm : 0 < m)
    {p : Shell 2} {q : Shell 3} (hp : total p = (m,0)) (a : Fin 3) :
    |hardDistance p q a - lateHardMinimum η a (p,q)| ≤ η := by
  rw [lateHard_distance_eq hm hp a]
  obtain ⟨hlo,hhi⟩ := lateHard_minimum_bounds hη
    (lateHardChord 0 (a+1) (p,q)) (lateHardChord 1 (a+1) (p,q))
    (lateHardChord 0 (a+2) (p,q)) (lateHardChord 1 (a+2) (p,q))
  unfold lateHardMinimum
  rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
  linarith only [hlo]

/-- The weight error costs the smoothing width away from the two cone caps.
The estimate is on unit rest shapes at every positive common mass. -/
theorem late_cut_difference (D : ℝ) (hD : 1 ≤ D) :
    ∃ C ≥ (1 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) 1,
      ∀ (k : ℕ), (4 : ℝ)^k ≤ D/δ →
      ∀ (o : Bool) (p : Shell 2) (q : Shell 3) (m : ℝ), 0 < m →
      total p = (1,0) → total q = (1,0) → ∀ a,
      let W := lateCutWeight η k o (m • p) (m • q) a
      ‖W‖ ≤ 1 ∧
        |canonicalActiveBands.angular k (markDistance o (m • p) (m • q) a) - W| ≤
          C/δ * (if ∃ b, (p,q) ∈ lateConeBad η b then 1 else η) := by
  obtain ⟨E,hE,hderiv⟩ := late_angular_jet
  let C := max 1 (E*D)
  refine ⟨C,le_max_left _ _, ?_⟩
  intro δ hδ η hη k hk o p q m hm hp _ a
  let z := fun (b : Fin 3) => (p,q) ∈ lateConeBad η b
  have hED₀ : 0 ≤ E*D := mul_nonneg hE (zero_le_one.trans hD)
  have hratio : 0 ≤ C/δ := div_nonneg (hED₀.trans (le_max_right _ _)) hδ.1.le
  have hwidth : η ≤ (if ∃ b, z b then 1 else η) := by
    split
    · exact hη.2
    · exact le_rfl
  let θ := canonicalActiveBands.angular k
  have hθ (x : ℝ) : θ x ∈ Icc (0 : ℝ) 1 :=
    ⟨canonicalActiveBands.nonneg k x,
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using lateCut_angular_norm k x)⟩
  cases o
  · let u := hardDistance (m • p) (m • q) a
    let v := lateHardMinimum η a (m • p,m • q)
    change ‖θ v‖ ≤ 1 ∧ |θ u - θ v| ≤ C/δ * (if ∃ b, z b then 1 else η)
    refine ⟨lateCut_angular_norm k v, ?_⟩
    have hvu : |u-v| ≤ η := lateCut_hard_error hη.1.le hm (lateCut_scaled_total p hm hp) a
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ)) (f := θ)
      (fun x _ => (canonicalActiveBands.smooth k 1).differentiable one_ne_zero x)
      (fun x _ => hderiv k x) convex_univ (mem_univ v) (mem_univ u)
    have hED : E * (4 : ℝ)^k ≤ C/δ := calc
      _ ≤ E * (D/δ) := mul_le_mul_of_nonneg_left hk hE
      _ = E*D/δ := (mul_div_assoc _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hδ.1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
    exact (hLip.trans (mul_le_mul hED hvu (abs_nonneg _) hratio)).trans
      (mul_le_mul_of_nonneg_left hwidth hratio)
  · let u := originalDistance (m • p) (m • q) a
    let r := lateOriginalCone η (m • p) (m • q) a
    have hr : r ∈ Icc (0 : ℝ) 1 := lateCut_cone_mem η (m • p) (m • q) a
    change ‖θ u * r‖ ≤ 1 ∧ |θ u - θ u * r| ≤ C/δ * (if ∃ b, z b then 1 else η)
    refine ⟨?_, ?_⟩
    · rw [Real.norm_of_nonneg (mul_nonneg (hθ u).1 hr.1)]
      exact (mul_le_of_le_one_right (hθ u).1 hr.2).trans (hθ u).2
    · by_cases hbad : ∃ b, z b
      · rw [ite_eq_left hbad, mul_one, abs_of_nonneg
          (sub_nonneg.mpr (mul_le_of_le_one_right (hθ u).1 hr.2))]
        exact ((sub_le_self _ (mul_nonneg (hθ u).1 hr.1)).trans (hθ u).2).trans
          ((le_div_iff₀ hδ.1).mpr
            (by simpa only [one_mul] using hδ.2.trans (le_max_left _ _)))
      · have hr' : r = 1 := (lateCut_originalCone_dilate η p q hm hp a).trans
          (lateCut_originalCone_eq_one hη.1 hp (fun ha => hbad ⟨a,ha⟩))
        rw [ite_eq_right hbad, hr', mul_one, sub_self, abs_zero]
        exact mul_nonneg hratio hη.1.le

end QG.Scalar.Scattering
