import QG.Scalar.Laboratory.Dials.LabTriangleMoved
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! The bounded interaction on the labelled sector before compression to
the finite fibres. It acts by the moved low dial with the actual Gram cutoff. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Recognition QG.Scalar.Laboratory QG.Scalar.Laboratory.LabTriangle
open private movedUnitary moved_eq movedUnitary_continuous movedUnitary_symm_continuous
  from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private labels_atFrameLinear labels_atFrameLp from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

variable {c : Constants} {x : Realized c} {j : ℕ}

def dialAt (x : Realized c) (j : ℕ) (d : Op x.H) (X : Forty) : Op x.H :=
  let V := moved x triangle (physicalS j) X
  (triangle.ζ (gram X) : ℂ) • (V * d * V.adjoint)

variable (x) (j) (d : Op x.H)

private theorem dialAt_apply (X : Forty) (v : x.H.E) :
    dialAt x j d X v =
      (triangle.ζ (gram X) : ℂ) • movedUnitary x (physicalS j) X
        (d ((movedUnitary x (physicalS j) X).symm v)) := by
  dsimp only [dialAt]
  rw [moved_eq]
  have h : (unitaryOp (movedUnitary x (physicalS j) X)).adjoint =
      unitaryOp (movedUnitary x (physicalS j) X).symm :=
    (movedUnitary x (physicalS j) X).adjoint_eq_symm
  rw [h]
  rfl

theorem dialAt_le (X : Forty) (v : x.H.E) : ‖dialAt x j d X v‖ ≤ ‖d‖ * ‖v‖ := by
  rw [dialAt_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (triangle.smooth.2 _).1,
    LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (triangle.smooth.2 _).2).trans
    (by simpa only [LinearIsometryEquiv.norm_map] using
      d.le_opNorm ((movedUnitary x (physicalS j) X).symm v))

theorem dialAt_selfAdjoint (hd : IsSelfAdjoint d) (X : Forty) :
    IsSelfAdjoint (dialAt x j d X) := by
  have h : star d = d := hd
  unfold IsSelfAdjoint dialAt
  simp only [star_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← ContinuousLinearMap.star_eq_adjoint, star_star, h, mul_assoc]

set_option maxHeartbeats 750000 in
/-- Continuity in the vector as well as the position. The Gram cutoff
vanishes in a neighborhood of every degenerate pair of axes. -/
theorem dialAt_continuous : Continuous fun z : Forty × x.H.E => dialAt x j d z.1 z.2 := by
  let f (z : Forty × x.H.E) := dialAt x j d z.1 z.2
  have hcut : Continuous (fun X : Forty => (triangle.ζ (gram X) : ℂ)) :=
    Complex.continuous_ofReal.comp ((triangle.smooth.1 0).continuous.comp gram_continuous)
  let G := (Prod.fst ⁻¹' good : Set (Forty × x.H.E))
  let X (z : G) : good := ⟨z.val.1, z.property⟩
  have hX : Continuous X := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hc : ContinuousOn f G := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : G => dialAt x j d (X z) z.val.2)
    simp_rw [dialAt_apply]
    apply Continuous.smul (hcut.comp (continuous_subtype_val.comp hX))
    apply continuousAction (fun z : G => movedUnitary x (physicalS j) (X z))
      (fun v => (movedUnitary_continuous x _ v).comp hX)
    apply d.continuous.comp
    exact continuousAction (fun z : G => (movedUnitary x (physicalS j) (X z)).symm)
      (fun v => (movedUnitary_symm_continuous x _ v).comp hX) (continuous_snd.comp continuous_subtype_val)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z.1 ∈ good
  · exact hc.continuousAt ((good_open.preimage continuous_fst).mem_nhds hz)
  · have hi (i : Fin 3) : Continuous (fun z : Forty × x.H.E => gram z.1 i) :=
      (continuous_apply i).comp (gram_continuous.comp continuous_fst)
    have he : Continuous (fun z : Forty × x.H.E => determinant (gram z.1)) :=
      ((hi 0).mul (hi 1)).sub ((hi 2).pow 2)
    have hlt : determinant (gram z.1) < (1:ℝ)/4 :=
      (le_of_not_gt hz).trans_lt (by norm_num)
    have hEq : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [he.continuousAt (x := z) |>.eventually (gt_mem_nhds hlt)] with y hy
      have hy' : triangle.ζ (gram y.1) = 0 := cutoff_zero _ (Or.inl (le_of_lt hy))
      simp [f, dialAt, hy']
    exact continuousAt_const.congr hEq.symm

variable {x j d}

private theorem dial_mem (d : Op x.H) (j : ℕ) (v : Forty → x.H.E)
    (hv : MemLp v 2 volume) : MemLp (fun X => dialAt x j d X (v X)) 2 volume := by
  have hg : AEStronglyMeasurable (fun X => (X, v X)) volume :=
    stronglyMeasurable_id.aestronglyMeasurable.prodMk hv.aestronglyMeasurable
  have hm := (dialAt_continuous x j d).comp_aestronglyMeasurable hg
  apply (hv.const_smul ‖d‖).of_le hm
  exact ae_of_all _ fun X => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact dialAt_le x j d X (v X)

private abbrev Sections (x : Realized c) := Lp x.H.E 2 (volume : Measure Forty)

private def dialOp (x : Realized c) (j : ℕ) (d : Op x.H) :
    Sections x →L[ℂ] Sections x :=
  let F (v : Sections x) := (dial_mem d j v (Lp.memLp v)).toLp _
  have hF (v : Sections x) : F v =ᵐ[volume] fun X => dialAt x j d X (v X) :=
    (dial_mem d j v (Lp.memLp v)).coeFn_toLp
  let T : Sections x →ₗ[ℂ] Sections x := {
    toFun := F
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [hF (u+v), hF u, hF v, Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)]
        with X ha hu hv h₁ h₂
      rw [ha, h₂, Pi.add_apply, h₁, Pi.add_apply, hu, hv, map_add]
    map_smul' := fun a v => by
      apply Lp.ext
      filter_upwards [hF (a • v), hF v, Lp.coeFn_smul a v, Lp.coeFn_smul a (F v)]
        with X ha hv h₁ h₂
      rw [RingHom.id_apply, ha, h₂, Pi.smul_apply, h₁, Pi.smul_apply, hv, map_smul] }
  T.mkContinuous ‖d‖ fun v => by
    rw [show ‖d‖ * ‖v‖ = ‖‖d‖ • v‖ by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg d)]]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hF v, Lp.coeFn_smul ‖d‖ v] with X hv he
    change ‖F v X‖ ≤ ‖(‖d‖ • v) X‖
    rw [hv, he, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg d)]
    exact dialAt_le x j d X (v X)

private theorem dialOp_apply (v : Sections x) :
    dialOp x j d v =ᵐ[volume] fun X => dialAt x j d X (v X) :=
  (dial_mem d j v (Lp.memLp v)).coeFn_toLp

private theorem dialOp_le : ‖dialOp x j d‖ ≤ ‖d‖ := by
  unfold dialOp
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg d) _

private theorem dialOp_symmetric (hd : IsSelfAdjoint d) (u v : Sections x) :
    ⟪u, dialOp x j d v⟫_ℂ = ⟪dialOp x j d u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dialOp_apply (j := j) (d := d) v, dialOp_apply (j := j) (d := d) u]
    with X hv hu
  rw [hu, hv, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, (show star (dialAt x j d X) = _ from
      dialAt_selfAdjoint x j d hd X)]

private def readFrame (D : Labels x j) (hj : 2 ≤ j) : x.H.E →L[ℂ] Sections x :=
  let hMem (v : x.H.E) := (labels_atFrame_l2_le D v hj).1
  (labels_atFrameLp D hMem).mkContinuous 1 fun v => by
    rw [one_mul]
    exact labels_atFrame_toLp_norm_le D v hj (hMem v)

private theorem readFrame_apply (D : Labels x j) (hj : 2 ≤ j) (v : x.H.E) :
    readFrame D hj v =ᵐ[volume] D.atFrame v :=
  (labels_atFrame_l2_le D v hj).1.coeFn_toLp

private theorem readFrame_le (D : Labels x j) (hj : 2 ≤ j) : ‖readFrame D hj‖ ≤ 1 := by
  unfold readFrame
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The actual labelled interaction is defined before choosing any
finite-fibre projection. -/
def interaction (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H) : Op x.H :=
  (readFrame D hj).adjoint.comp ((dialOp x j d).comp (readFrame D hj))

theorem interaction_norm (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H) :
    ‖interaction D hj d‖ ≤ ‖d‖ := by
  unfold interaction
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hv := readFrame_le D hj
  apply (mul_le_of_le_one_left (norm_nonneg _) hv).trans
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans dialOp_le)

theorem interaction_selfAdjoint (D : Labels x j) (hj : 2 ≤ j) (hd : IsSelfAdjoint d) :
    IsSelfAdjoint (interaction D hj d) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [interaction, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  exact (dialOp_symmetric hd _ _).symm

theorem interaction_shifted (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H) :
    internalAction D triangle d (interaction D hj d) := by
  refine ⟨fun v => (labels_atFrame_l2_le D v hj).1, fun v u => ?_⟩
  intro row
  let A := readFrame D hj
  let T := dialOp x j d
  have he : (fun X => ⟪A v X, T (A u) X⟫_ℂ) =ᵐ[volume] row := by
    filter_upwards [dialOp_apply (j := j) (d := d) (A u), readFrame_apply D hj v, readFrame_apply D hj u]
      with X hx hv hu
    change ⟪A v X, dialOp x j d (A u) X⟫_ℂ = row X
    rw [hx]
    change ⟪readFrame D hj v X, dialAt x j d X (readFrame D hj u X)⟫_ℂ = _
    rw [hv, hu]
    simp only [row, dialAt, smul_apply, inner_smul_right]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (A v) (T (A u))).congr he, ?_⟩
  change ⟪v, A.adjoint (T (A u))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae he

end QG.Scalar.Measurements.Laboratory
