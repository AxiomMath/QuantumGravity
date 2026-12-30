import QG.Scalar.Geometry.Spacetime.CausalSeedAssembly

/-! Equality in two smooth coordinate charts gives an oriented comparison
germ, carrying the original scalar and marks. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem norm_tangent_of_speed {A : Wait} {C : ℝ} (hC : CausalSpeedBound A C)
    {p : Four} (hp : p.1 ∈ A.times) {v : Four} (hv : metricPair (A.metric p) v v ≤ 0) :
    ‖v‖ ≤ max 1 C * |v.1| := by
  have hsp : ‖v.2‖ ≤ C * |v.1| := by
    rcases le_total 0 v.1 with ht|ht
    · rw [abs_of_nonneg ht]
      exact hC p hp v ht hv
    · have he : metricPair (A.metric p) (-v) (-v) = metricPair (A.metric p) v v := by
        simp only [metricPair, ← coordinate_apply, map_neg, mul_neg, neg_mul, neg_neg]
      have hn := hC p hp (-v) (neg_nonneg.mpr ht) (he.symm ▸ hv)
      simpa only [Prod.fst_neg,Prod.snd_neg,norm_neg,abs_of_nonpos ht] using hn
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le ((one_mul |v.1|).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    (hsp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

/-- A positive pure-time first component at the marked point preserves time
orientation on nearby causal tangents, uniformly by the original chart's
coordinate speed bound. -/
theorem eventually_preserves_orientation {A : Wait} {C : ℝ} (hC : CausalSpeedBound A C)
    {F : Four → Four} {p : Four} (hF : ContDiffAt ℝ 2 F p)
    {k : ℝ} (hk : 0 < k) (hT : ∀ v : Four, (fderiv ℝ F p v).1 = k * v.1) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ A.times → ∀ v : Four, metricPair (A.metric q) v v ≤ 0 →
      (0 < v.1 ↔ 0 < (fderiv ℝ F q v).1) := by
  let M := max 1 C
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hε : 0 < k / (2*M) := by positivity
  have hD := (hF.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hm := Metric.tendsto_nhds.mp hD.tendsto (k / (2*M)) hε
  filter_upwards [hm] with q hq hqT v hv
  have hd : ‖fderiv ℝ F q - fderiv ℝ F p‖ ≤ k / (2*M) := by
    rw [dist_eq_norm] at hq
    exact hq.le
  have he : |(fderiv ℝ F q v).1 - k * v.1| ≤ k / 2 * |v.1| := by
    let L := fderiv ℝ F q - fderiv ℝ F p
    have he₀ : |(fderiv ℝ F q v).1 - k * v.1| = ‖(L v).1‖ := by
      rw [← hT, Real.norm_eq_abs]
      rfl
    rw [he₀]
    calc
      _ ≤ ‖L v‖ := le_max_left _ _
      _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ k / (2*M) * (M * |v.1|) :=
        mul_le_mul hd (norm_tangent_of_speed hC hqT hv) (norm_nonneg _) hε.le
      _ = _ := by field_simp
  constructor
  · intro hv₁
    rw [abs_of_pos hv₁, abs_le] at he
    have hh := mul_pos hk hv₁
    nlinarith only [he.1,hh]
  · intro hv₁
    by_contra! hn
    rw [abs_of_nonpos hn, abs_le] at he
    have hh := mul_nonpos_of_nonneg_of_nonpos hk.le hn
    nlinarith only [he.2,hh,hv₁]

theorem jacobian_inverse_apply (C : OpenPartialHomeomorph Four Four)
    (hC : ContDiffOn ℝ 1 C C.source) (hCs : ContDiffOn ℝ 1 C.symm C.target)
    {p : Four} (hp : p ∈ C.source) (v : Four) :
    fderiv ℝ C.symm (C p) (fderiv ℝ C p v) = v := by
  have hC' := (hC.contDiffAt (C.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hY := (hCs.contDiffAt (C.open_target.mem_nhds (C.map_source hp))).differentiableAt one_ne_zero
  have he : (C.symm : Four → Four) ∘ C =ᶠ[𝓝 p] id :=
    Filter.mem_of_superset (C.open_source.mem_nhds hp) fun _ h => C.left_inv h
  exact DFunLike.congr_fun ((hY.hasFDerivAt.comp p hC'.hasFDerivAt).fderiv.symm.trans
    (he.fderiv_eq.trans fderiv_id)) v

private def metricBilinear (g : Tensor) : Four →L[ℝ] Four →L[ℝ] ℝ :=
  ∑ i, ∑ j, g i j • (coordinate i).smulRight (coordinate j)

private theorem metricBilinear_apply (g : Tensor) (v w : Four) :
    metricBilinear g v w = metricPair g v w := by
  simp only [metricBilinear, metricPair, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coordinate_apply, smul_eq_mul, mul_assoc]

theorem metricPair_of_pullMetric (H : Four → Four) (g : Metric4) (q v w : Four) :
    metricPair (pullMetric H g q) v w =
      metricPair (g (H q)) (fderiv ℝ H q v) (fderiv ℝ H q w) := by
  let D := fderiv ℝ H q
  let G := g (H q)
  calc
    metricPair (pullMetric H g q) v w =
        ∑ i, ∑ j, metricPair G (D (unit4 i)) (D (unit4 j)) * at4 v i * at4 w j := by
      rw [pullMetric_eq]
      rfl
    _ = metricBilinear G (D v) (D w) := by
      rw [linear_expansion D v, linear_expansion D w]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, metricBilinear_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := metricBilinear_apply _ _ _

/-- A common target on which two chart pullbacks agree yields an oriented
isometry germ, with both prescribed marked-slice values. -/
theorem openComparison_of_chart_agreement {A B : Wait} {O O' : Set Space3}
    (σ : SliceIdentification O O') {r : Space3}
    (C D : OpenPartialHomeomorph Four Four)
    (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hD : ∀ n : ℕ, ContDiffOn ℝ n D D.source ∧ ContDiffOn ℝ n D.symm D.target)
    {U : Set Four} (hU : IsOpen U) (hUC : U ⊆ C.target) (hUD : U ⊆ D.target)
    (hCr : (A.time,r) ∈ C.source) (hUr : C (A.time,r) ∈ U)
    (hCT : ∀ p ∈ C.source, p.1 ∈ A.times) (hDT : ∀ p ∈ D.source, p.1 ∈ B.times)
    (hGeom : EqOn (pullMetric C.symm A.metric) (pullMetric D.symm B.metric) U)
    (hScalar : EqOn (A.scalar ∘ C.symm) (B.scalar ∘ D.symm) U)
    {CA : ℝ} (hCA : CausalSpeedBound A CA)
    {k : ℝ} (hk : 0 < k)
    (hTime : ∀ v : Four, (fderiv ℝ ((D.symm : Four → Four) ∘ C) (A.time,r) v).1 = k * v.1)
    (hFor : ∀ w ∈ O, (A.time,w) ∈ C.source → C (A.time,w) ∈ U →
      D.symm (C (A.time,w)) = (B.time,σ.toFun w))
    (hBack : ∀ w ∈ O', (B.time,w) ∈ D.source → D (B.time,w) ∈ U →
      C.symm (D (B.time,w)) = (A.time,σ.invFun w)) :
    ∃ P : OpenComparison A B, (A.time,r) ∈ P.source ∧
      (∀ p ∈ P.source, p.1 ∈ A.times) ∧ (∀ p ∈ P.target, p.1 ∈ B.times) ∧
      (∀ w ∈ O, (A.time,w) ∈ P.source → P.toFun (A.time,w) = (B.time,σ.toFun w)) ∧
      (∀ w ∈ O', (B.time,w) ∈ P.target → P.invFun (B.time,w) = (A.time,σ.invFun w)) := by
  let R := (C.symm.restrOpen U hU).symm
  let E := R.trans D.symm
  have hES {p : Four} (hp : p ∈ E.source) : p ∈ C.source ∧ C p ∈ U := ⟨hp.1.1,hp.1.2⟩
  have hET {p : Four} (hp : p ∈ E.target) : p ∈ D.source ∧ D p ∈ U :=
    ⟨hp.1,hp.2.2⟩
  have hE (n : ℕ) : ContDiffOn ℝ n E E.source ∧ ContDiffOn ℝ n E.symm E.target :=
    ⟨((hD n).2.comp ((hC n).1.mono fun _ hp => (hES hp).1) fun _ hp => hUD (hES hp).2),
     ((hC n).2.comp ((hD n).1.mono fun _ hp => (hET hp).1) fun _ hp => hUC (hET hp).2)⟩
  have hrE : (A.time,r) ∈ E.source := ⟨⟨hCr,hUr⟩,hUD hUr⟩
  have hE₂ : ContDiffAt ℝ 2 ((D.symm : Four → Four) ∘ C) (A.time,r) :=
    (hE 2).1.contDiffAt (E.open_source.mem_nhds hrE)
  obtain ⟨N,hN,hNo,hrN⟩ := mem_nhds_iff.mp (eventually_preserves_orientation hCA hE₂ hk hTime)
  let F := E.restrOpen N hNo
  have hFS {p : Four} (hp : p ∈ F.source) : p ∈ C.source ∧ C p ∈ U :=
    hES hp.1
  have hFT {p : Four} (hp : p ∈ F.target) : p ∈ D.source ∧ D p ∈ U :=
    hET hp.1
  let P : OpenComparison A B :=
    { source := F.source
      target := F.target
      source_open := F.open_source
      target_open := F.open_target
      toFun := F
      invFun := F.symm
      maps := F.mapsTo
      invMaps := F.mapsTo_symm
      leftInv := F.leftInvOn
      rightInv := F.rightInvOn
      smooth := fun n => ⟨(hE n).1.mono inter_subset_left,(hE n).2.mono inter_subset_left⟩
      carriesScalar := fun p hp => by
        have hm := hScalar (hFS hp).2
        change A.scalar (C.symm (C p)) = B.scalar (D.symm (C p)) at hm
        rw [C.left_inv (hFS hp).1] at hm
        exact hm
      isometry := fun p hp v w => by
        obtain ⟨hpC,hpU⟩ := hFS hp
        have hC' := ((hC 1).1.contDiffAt (C.open_source.mem_nhds hpC)).differentiableAt one_ne_zero
        have hD' := ((hD 1).2.contDiffAt (D.open_target.mem_nhds (hUD hpU))).differentiableAt one_ne_zero
        have hDer := (hD'.hasFDerivAt.comp p hC'.hasFDerivAt).fderiv
        have he := congrArg (fun g => metricPair g (fderiv ℝ C p v) (fderiv ℝ C p w)) (hGeom hpU)
        rw [metricPair_of_pullMetric, metricPair_of_pullMetric, C.left_inv hpC,
          jacobian_inverse_apply C (hC 1).1 (hC 1).2 hpC,
          jacobian_inverse_apply C (hC 1).1 (hC 1).2 hpC] at he
        change _ = metricPair (B.metric (D.symm (C p))) (fderiv ℝ ((D.symm : Four → Four) ∘ C) p v)
          (fderiv ℝ ((D.symm : Four → Four) ∘ C) p w)
        rw [hDer]
        exact he
      future := fun p hp v hv => hN hp.2 (hCT p (hFS hp).1) v hv.le }
  refine ⟨P, ⟨hrE,hrN⟩, fun p hp => hCT p (hFS hp).1, fun p hp => hDT p (hFT hp).1, ?_, ?_⟩
  · exact fun w hw hp => hFor w hw (hFS hp).1 (hFS hp).2
  · exact fun w hw hp => hBack w hw (hFT hp).1 (hFT hp).2

end QG.Scalar.Geometry
