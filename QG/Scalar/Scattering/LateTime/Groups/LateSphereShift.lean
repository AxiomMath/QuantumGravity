import QG.Scalar.Scattering.LateTime.Groups.LateSphereCancel

/-! A quantitative relative momentum test using translations on a small
sphere. Only a difference of the amplitude on that sphere is used. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private clusterSphere_cis_norm clusterSphere_cis_add clusterSphere_cis_continuous
  from QG.Scalar.Scattering.Clustering.ClusterSphere

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem late_sphere_step {a b d : ℝ} {u v : ℂ} {D η : ℝ}
    (hη : 0 ≤ η) (hu : ‖u‖ ≤ D)
    (he : |b-a-d| ≤ 2*η) (hv : ‖v-u‖ ≤ D*η) :
    ‖cis b * v - cis d * (cis a * u)‖ ≤ 3*D*η := by
  rw [← mul_assoc,← clusterSphere_cis_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cis b * u) _).trans ?_
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,clusterSphere_cis_norm,one_mul]
  have h : ‖cis b - cis (d+a)‖ ≤ 2*η :=
    (late_cis_difference b (d+a)).trans (by rwa [show b-(d+a) = b-a-d by ring])
  exact (add_le_add hv (mul_le_mul h hu (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem late_sphere_shift {e : Space3 → ℝ} {f : Space3 → ℂ} {η h D : ℝ}
    {S : Set Space3} (he : Measurable e) (hf : Measurable f) (hη : 0 < η)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hD : 0 ≤ D)
    (hb : ∀ y, ‖f y‖ ≤ D) (hs : ∀ y, 1 < ‖y‖ → f y = 0)
    (hd : ∀ y u, ‖u‖ ≤ h → ‖f (y+u) - f y‖ ≤ D*η)
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hg : ∀ y, ‖y‖ ≤ 2 → y ∉ S → ∃ w : Space3, 1 ≤ ‖w‖*η ∧
      ∀ a : Angle, |e (y+h • a.val) - e y - ⟪w,a.val⟫_ℝ| ≤ 2*η) :
    ‖∫ y, cis (e y) * f y‖ ≤ 2*D *
      (3 * (volume : Measure Space3).real (Metric.closedBall 0 2) * η + volume.real S) := by
  let T := Metric.closedBall (0 : Space3) 2
  let u (a : Angle) := h • a.val
  have hu (a : Angle) : ‖u a‖ = h := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg hh.1.le,mem_sphere_zero_iff_norm.mp a.property,mul_one]
  let H (y : Space3) := cis (e y) * f y
  let G (z : Angle × Space3) := H (z.2 + u z.1)
  let B (y : Space3) := T.indicator (fun _ => 3*D*η) y + S.indicator (fun _ => D) y
  have hT : MeasurableSet T := measurableSet_closedBall
  have hH : Measurable H := (clusterSphere_cis_continuous.measurable.comp he).mul hf
  have hG : Measurable G := hH.comp (measurable_snd.add
    ((measurable_subtype_coe.comp measurable_fst).const_smul h))
  have hGnorm (a : Angle) (y : Space3) : ‖G (a,y)‖ ≤ D := by
    simp only [G,H,norm_mul,clusterSphere_cis_norm,one_mul]
    exact hb _
  have hGzero (a : Angle) (y : Space3) (hy : y ∉ T) : G (a,y) = 0 := by
    have hy' : 2 < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
    have hle := norm_sub_le (y+u a) (u a)
    rw [add_sub_cancel_right,hu] at hle
    simp only [G,H,hs _ (by linarith [hh.2] : 1 < ‖y+u a‖),mul_zero]
  have hTI (C : ℝ) : Integrable (T.indicator (fun _ => C)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator hT
  have hSI : Integrable (S.indicator (fun _ => D)) volume :=
    (integrableOn_const hfin).integrable_indicator hS
  have hGI : Integrable G (phaseTwo.prod volume) := by
    have h1 : Integrable (fun _ : Angle => (1 : ℝ)) phaseTwo := integrable_const _
    refine (h1.mul_prod (hTI D)).mono' hG.aestronglyMeasurable (.of_forall ?_)
    rintro ⟨a,y⟩
    by_cases hy : y ∈ T
    · simpa only [one_mul,indicator_of_mem hy] using hGnorm a y
    · simp only [hGzero a y hy,norm_zero,indicator_of_notMem hy,mul_zero,le_refl]
  have hI (a : Angle) : (∫ y, G (a,y)) = ∫ y, H y :=
    integral_add_right_eq_self H (u a)
  have hBI : Integrable B volume := (hTI _).add hSI
  refine (late_sphere_cancel hGI hI hBI (.of_forall ?_)).trans_eq ?_
  · intro y
    have hB : 0 ≤ B y := add_nonneg (indicator_nonneg (fun _ _ => by positivity) y)
      (indicator_nonneg (fun _ _ => hD) y)
    by_cases hy : y ∈ T
    · by_cases hbad : y ∈ S
      · refine ⟨0,0,by simp,fun a => ?_⟩
        unfold B
        rw [mul_zero,sub_zero,indicator_of_mem hbad]
        exact (hGnorm a y).trans (le_add_of_nonneg_left
          (indicator_nonneg (fun _ _ => by positivity) _))
      obtain ⟨w,hw,hmodel⟩ := hg y (mem_closedBall_zero_iff.mp hy) hbad
      have hBy : B y = 3*D*η := by
        unfold B
        rw [indicator_of_mem hy,indicator_of_notMem hbad,add_zero]
      refine ⟨w,H y,?_,fun a => ?_⟩
      · unfold H
        rw [norm_mul,clusterSphere_cis_norm,one_mul,hBy]
        refine (hb y).trans ?_
        calc
          D ≤ 3*D*1 := by linarith
          _ ≤ 3*D*(‖w‖*η) := mul_le_mul_of_nonneg_left hw (by positivity)
          _ = _ := by ring
      · rw [hBy]
        exact late_sphere_step hη.le (hb _) (hmodel a) (hd y (u a) (hu a).le)
    · exact ⟨0,0,by simp,fun a => by simpa only [hGzero a y hy,mul_zero,sub_zero,
        norm_zero] using hB⟩
  · unfold B
    rw [integral_add (hTI _) hSI,integral_indicator hT,integral_indicator hS,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
    unfold T
    ring

end QG.Scalar.Scattering
