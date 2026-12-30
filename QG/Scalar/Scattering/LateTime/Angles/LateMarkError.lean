import QG.Scalar.Scattering.LateTime.Angles.LateMarkFrame
import QG.Scalar.Scattering.LateTime.Angles.LateConeGauge
import QG.Scalar.Scattering.LateTime.Angles.LateCutDifference

/-! Estimate the two angular regularizations in laboratory coordinates.
Only the weight is changed. The zeroth logarithmic jet controls every
original laboratory slot down to the incident mass floor. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private lateCut_angular_norm from QG.Scalar.Scattering.LateTime.Angles.LateCutWeight

def lateCutMark (A : CollisionData) (c : Constants) (o : Bool) (k : ℕ) (η : ℝ) : KernelRS 2 3 :=
  lateMarkedKernel A c o (fun p q => lateCutWeight η k o (latePhysicalRest p) (latePhysicalRest q))

private theorem late_mark_sum {w v : Fin 3 → ℝ} {F : Fin 3 → ℂ} {B G : ℝ}
    (hf : ∀ a, ‖F a‖ ≤ B) (hw : ∀ a, ‖w a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1 ∧ |w a - v a| ≤ G) :
    let S (u : Fin 3 → ℝ) := ∑ a, (u a : ℂ) * F a
    ‖S w‖ ≤ 3*B ∧ ‖S v‖ ≤ 3*B ∧ ‖S w - S v‖ ≤ 3*G*B := by
  intro S
  have hs (u : Fin 3 → ℝ) (C : ℝ) (h : ∀ a, ‖u a‖ ≤ C) : ‖S u‖ ≤ 3*C*B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, C*B := Finset.sum_le_sum fun a _ => by
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul (h a) (hf a) (norm_nonneg _) ((norm_nonneg _).trans (h a))
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  refine ⟨by simpa only [mul_one] using hs w 1 hw,
    by simpa only [mul_one] using hs v 1 (fun a => (hv a).1),?_⟩
  have he : S w - S v = S (w-v) := by
    simp only [S,Pi.sub_apply,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  exact hs _ G (fun a => by rw [Real.norm_eq_abs]; exact (hv a).2)

set_option maxHeartbeats 750000 in
theorem late_mark_error (A : CollisionData) (c : Constants) (hA : A.ratio = ratio)
    (hR : A.Rs ≤ 1/2) (D : ℝ) (hD : 1 ≤ D) :
    ∃ b : ℕ, ∃ L ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ (k : ℕ),
      (4 : ℝ)^k ≤ D/δ → ∀ o, LateCutError (m:=0) (l:=1)
        (weightedMark A c o (canonicalActiveBands.angular k)) (lateCutMark A c o k η)
        δ (L*η/δ^b) := by
  obtain ⟨b,H,hH,hentry⟩ := late_marked_entry_bound A c hA hR
  obtain ⟨C,hC,hdiff⟩ := late_cut_difference D hD
  obtain ⟨J,hJ,harea⟩ := late_cone_gauge
  let V := 3*C*H
  refine ⟨(b+1)*2,V^2*J,by positivity,?_⟩
  intro δ hδ η hη k hk o
  let B := H/δ^b
  let T := V/δ^(b+1)
  let F := fun z => ENNReal.ofReal (T^2) * ENNReal.ofReal (lateConeGauge η z ^ 2)
  have hF := ((measurable_lateConeGauge η).pow_const 2).ennreal_ofReal
  refine ⟨3*B,by unfold B; positivity [hδ.1],F,measurable_const.mul hF,?_,?_⟩
  · unfold F
    rw [lintegral_const_mul _ hF]
    refine (mul_le_mul_of_nonneg_left (harea η hη) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold T
    rw [div_pow,← pow_mul]
    ring
  intro p q he hp hE hm _ _ i j
  have hq : total q ∈ futureCone := he ▸ hp
  let M := invariantMass (total p)
  have hM : M ∈ Icc δ 1 := ⟨hm,(mass_le_lab_energy _ hp).trans hE⟩
  let z := (restShape p,restShape q)
  let w := fun a => canonicalActiveBands.angular k (markDistance o p q a)
  let v := lateCutWeight η k o (latePhysicalRest p) (latePhysicalRest q)
  have hv (a : Fin 3) : ‖v a‖ ≤ 1 ∧ |w a-v a| ≤ C/δ * lateConeGauge η z := by
    have h := hdiff δ hδ η hη k hk o (restShape p) (restShape q) M
      (hδ.1.trans_le hm) (total_restShape _ hp) (total_restShape _ hq) a
    unfold v w
    rw [late_marked_distance hp he,latePhysicalRest,latePhysicalRest,← he]
    exact h
  obtain ⟨hw,hv',hd⟩ := late_mark_sum (F:=markEntry A c o p q i j)
    (hentry _ hδ o p q hp he hM i j) (fun a => lateCut_angular_norm k _) hv
  refine ⟨hw,hv',?_⟩
  change _ ≤ ENNReal.ofReal (T^2) * ENNReal.ofReal (lateConeGauge η z ^ 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine hd.trans_eq ?_
  unfold T V
  rw [pow_succ]
  ring

end QG.Scalar.Scattering
