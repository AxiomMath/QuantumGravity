import QG.Scalar.Geometry.Spacetime.NormalGaussVariation
import QG.Scalar.Geometry.Spacetime.SignedRestartProfile
import QG.Scalar.Fields.Reconstruction.CausalCone

/-! The ADM pairing and causal access of a timelike normal radial segment. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

/-- Two causal vectors with nonnegative coordinate time components have
nonpositive ADM pairing. -/
theorem adm_metricPair_nonpos_of_future {h : Mat3} {N : ℝ} {V : Space3} (hh : h.PosDef)
    {u v : Four} (hu : 0 ≤ u.1) (hv : 0 ≤ v.1)
    (hU : metricPair (assemble h N (fun j => V j)) u u ≤ 0)
    (hV : metricPair (assemble h N (fun j => V j)) v v ≤ 0) :
    metricPair (assemble h N (fun j => V j)) u v ≤ 0 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp hh.1
  let a := (fun j => u.2 j) + u.1 • (fun j => V j)
  let b := (fun j => v.2 j) + v.1 • (fun j => V j)
  have ha : admSpatialPair h a a ≤ N^2*u.1^2 := by
    rw [adm_metricPair h N _ hs] at hU
    change -(N^2)*u.1*u.1 + admSpatialPair h a a ≤ 0 at hU
    nlinarith only [hU]
  have hb : admSpatialPair h b b ≤ N^2*v.1^2 := by
    rw [adm_metricPair h N _ hs] at hV
    change -(N^2)*v.1*v.1 + admSpatialPair h b b ≤ 0 at hV
    nlinarith only [hV]
  have hb₀ : 0 ≤ admSpatialPair h b b := by
    simpa only [star_trivial,admSpatialPair] using hh.posSemidef.dotProduct_mulVec_nonneg b
  have hCS : admSpatialPair h a b ^ 2 ≤ admSpatialPair h a a * admSpatialPair h b b := by
    simpa only [star_trivial,pow_two,admSpatialPair] using hh.star_dotProduct_mulVec_mul_le a b
  have hAbs : |admSpatialPair h a b| ≤ N^2*u.1*v.1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    exact hCS.trans ((mul_le_mul ha hb hb₀ (by positivity)).trans_eq (by ring))
  rw [adm_metricPair h N _ hs]
  change -(N^2)*u.1*v.1 + admSpatialPair h a b ≤ 0
  linarith only [(le_abs_self _).trans hAbs]

private theorem normal_curve_reaches {A : Wait} {J : Set ℝ} (hJ : IsOpen J)
    {f v : ℝ → Four} (hf : ContDiffOn ℝ 1 f J) {T : ℝ} (hT : 0 ≤ T) (hTJ : Icc 0 T ⊆ J)
    (hCurve : ∀ t ∈ Icc 0 T, (f t).1 ∈ A.times ∧ HasDerivAt f (v t) t ∧
      metricPair (A.metric (f t)) (v t) (v t) ≤ 0)
    : ((∀ t ∈ Icc 0 T, 0 ≤ (v t).1) → Reaches A.metric A.times (f 0) (f T)) ∧
      ((∀ t ∈ Icc 0 T, (v t).1 ≤ 0) → Reaches A.metric A.times (f T) (f 0)) := by
  have hParam {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : a+b ∈ Icc 0 T)
      (hTime : ∀ t ∈ Icc 0 T, 0 ≤ b * (v t).1) : Reaches A.metric A.times (f a) (f (a+b)) := by
    let m (t : ℝ) := a+b*t
    have hms : ContDiff ℝ 1 m := contDiff_const.add (contDiff_const.mul contDiff_id)
    have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : m t ∈ Icc 0 T := by
      have hAff : m t = (1-t)*a+t*(a+b) := by dsimp only [m]; ring
      rw [hAff]
      exact (convex_Icc (0 : ℝ) T) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    obtain ⟨G,hG,hEq⟩ := smooth_extension_interval (hJ.preimage hms.continuous)
      (fun t ht => hTJ (hm t ht)) (hf.comp hms.contDiffOn (fun _ ht => ht))
    have h0 : G 0 = f a := by simpa only [Function.comp_apply,m,mul_zero,add_zero] using
      (hEq 0 (left_mem_Icc.mpr zero_le_one)).eq_of_nhds
    have h1 : G 1 = f (a+b) := by simpa only [Function.comp_apply,m,mul_one] using
      (hEq 1 (right_mem_Icc.mpr zero_le_one)).eq_of_nhds
    apply Relation.ReflTransGen.single
    refine ⟨G,h0,h1,hG,fun t ht => ?_⟩
    have h := hCurve (m t) (hm t ht)
    have hd : HasDerivAt m b t := by
      simpa only [m,id_eq,mul_one,zero_add] using (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul b)
    have hD := (h.2.1.scomp t hd).congr_of_eventuallyEq (hEq t ht)
    rw [hD.deriv,(hEq t ht).eq_of_nhds]
    refine ⟨h.1,hTime _ (hm t ht),?_⟩
    have hScale : metricPair (A.metric (f (m t))) (b • v (m t)) (b • v (m t)) =
        b^2 * metricPair (A.metric (f (m t))) (v (m t)) (v (m t)) := by
      simp only [metricPair,← coordinate_apply,map_smul,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change metricPair (A.metric (f (m t))) (b • v (m t)) (b • v (m t)) ≤ 0
    rw [hScale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.2.2
  constructor
  · intro hAbove
    simpa only [zero_add] using hParam (a := 0) (b := T)
      (left_mem_Icc.mpr hT) (by simpa only [zero_add] using right_mem_Icc.mpr hT)
      (fun t ht => mul_nonneg hT (hAbove t ht))
  · intro hBelow
    simpa only [add_neg_cancel] using hParam (a := T) (b := -T)
      (right_mem_Icc.mpr hT) (by simpa only [add_neg_cancel] using left_mem_Icc.mpr hT)
      (fun t ht => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT) (hBelow t ht))

/-- A smooth timelike segment is causal in the direction selected by the
sign of its terminal coordinate velocity. -/
theorem timelike_curve_reaches {A : Wait} {C : ℝ} (hSpeed : CausalSpeedBound A C)
    {J : Set ℝ} (hJ : IsOpen J) {f v : ℝ → Four} (hf : ContDiffOn ℝ 1 f J)
    {T : ℝ} (hT : 0 ≤ T) (hTJ : Icc 0 T ⊆ J) (hv : ContinuousOn v (Icc 0 T))
    (hCurve : ∀ t ∈ Icc 0 T, (f t).1 ∈ A.times ∧ HasDerivAt f (v t) t ∧
      metricPair (A.metric (f t)) (v t) (v t) < 0) :
    (0 < (v T).1 ∧ Reaches A.metric A.times (f 0) (f T)) ∨
      ((v T).1 < 0 ∧ Reaches A.metric A.times (f T) (f 0)) := by
  have hWeak (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (f t).1 ∈ A.times ∧ HasDerivAt f (v t) t ∧
      metricPair (A.metric (f t)) (v t) (v t) ≤ 0 :=
    ⟨(hCurve t ht).1,(hCurve t ht).2.1,(hCurve t ht).2.2.le⟩
  have hNonzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (v t).1 ≠ 0 := by
    intro he
    have h := hCurve t ht
    have hb := hSpeed _ h.1 (v t) he.ge h.2.2.le
    rw [he,mul_zero] at hb
    have hv0 : v t = 0 := Prod.ext he (norm_le_zero_iff.mp hb)
    have hAt0 : at4 (0 : Four) = 0 := funext (Fin.cases rfl fun _ => rfl)
    have hStrict := h.2.2
    simp only [hv0,metricPair,hAt0,Pi.zero_apply,mul_zero,Finset.sum_const_zero,lt_irrefl] at hStrict
  rcases lt_or_gt_of_ne (hNonzero T (right_mem_Icc.mpr hT)) with hNeg | hPos
  · have hAll (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (v t).1 < 0 := by
      by_contra! h
      have hSub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
      obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc' ht.2 (hv.fst.mono hSub) ⟨hNeg.le,h⟩
      exact hNonzero s (hSub hs) hs0
    exact Or.inr ⟨hNeg,(normal_curve_reaches hJ hf hT hTJ hWeak).2 (fun t ht => (hAll t ht).le)⟩
  · have hAll (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 < (v t).1 := by
      by_contra! h
      have hSub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
      obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc ht.2 (hv.fst.mono hSub) ⟨h,hPos.le⟩
      exact hNonzero s (hSub hs) hs0
    exact Or.inl ⟨hPos,(normal_curve_reaches hJ hf hT hTJ hWeak).1 (fun t ht => (hAll t ht).le)⟩

end QG.Scalar.Geometry
