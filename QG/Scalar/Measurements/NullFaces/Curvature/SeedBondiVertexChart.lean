import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiMove

/-! The signed quotient chart and the radius ratio at its vertex. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedBondi_vertex_columns
    (P : SeedDiamondRawInputs e z τ b) {u : ℝ} (hu : u ∈ P.U) :
    let L := fderiv ℝ P.q (u,0)
    (L (1,0)).1 < 0 ∧ (L (1,0)).2 = 0 ∧ 0 < (L (0,1)).2 := by
  intro L
  have h0 : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hq := (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds
    (show (u,(0:ℝ)) ∈ P.U ×ˢ P.S from ⟨hu,h0⟩))).differentiableAt (by simp)
  have hU : HasDerivAt (fun t : ℝ => P.q (t,0)) (L (1,0)) u :=
    hq.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u (0:ℝ)))
  have hR : HasDerivAt (fun r : ℝ => P.q (u,r)) (L (0,1)) 0 :=
    hq.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) u).prodMk (hasDerivAt_id' 0))
  have hUf : HasDerivAt (fun t : ℝ => (P.q (t,0)).1) (L (1,0)).1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hU
  have hUs : HasDerivAt (fun t : ℝ => (P.q (t,0)).2) (L (1,0)).2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hU
  have hRs : HasDerivAt (fun r : ℝ => (P.q (u,r)).2) (L (0,1)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hR
  have hW : HasDerivAt (fun t : ℝ => radialMap P.q (t,0) 0) ((L (1,0)).1,0) u := by
    simpa only [radialMap,smul_zero] using hUf.prodMk (hasDerivAt_const u (0:Space3))
  have hTime := (P.fields.vertex u hu).2.1
  rw [hW.deriv] at hTime
  have hAxis : HasDerivAt (fun t : ℝ => (P.q (t,0)).2) 0 u :=
    (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [P.open_u.mem_nhds hu] with t ht
      exact (P.fields.vertex t ht).1)
  obtain ⟨hv,d,hd,hRad⟩ := P.ray (u,0) ⟨hu,h0⟩
  have hRadS := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hRad
  refine ⟨hTime,hUs.deriv.symm.trans hAxis.deriv,?_⟩
  exact hRs.deriv ▸ hRadS.deriv.symm ▸ mul_pos hv hd

theorem SeedDiamondRawInputs.bondiVertex_bijective_derivative
    (P : SeedDiamondRawInputs e z τ b) {u : ℝ} (hu : u ∈ P.U) :
    Function.Bijective (fderiv ℝ P.q (u,0)) := by
  let L := fderiv ℝ P.q (u,0)
  obtain ⟨hT,hU,hR⟩ := seedBondi_vertex_columns P hu
  change (L (1,0)).1 < 0 at hT
  change (L (1,0)).2 = 0 at hU
  change 0 < (L (0,1)).2 at hR
  have hI : Function.Injective L := by
    apply (injective_iff_map_eq_zero L.toLinearMap).mpr
    intro v hv
    have he : v.1 • ((1,0) : QuotientPoint) + v.2 • ((0,1) : QuotientPoint) = v := by
      ext <;> simp
    have h := congrArg L he
    change L v = 0 at hv
    rw [hv,map_add,map_smul,map_smul] at h
    have h₂ := congrArg Prod.snd h
    change v.1 * (L (1,0)).2 + v.2 * (L (0,1)).2 = 0 at h₂
    have hv₂ : v.2 = 0 := by simpa [hU,hR.ne'] using h₂
    have h₁ := congrArg Prod.fst h
    change v.1 * (L (1,0)).1 + v.2 * (L (0,1)).1 = 0 at h₁
    have hv₁ : v.1 = 0 := by simpa [hv₂,hT.ne] using h₁
    exact Prod.ext hv₁ hv₂
  exact ⟨hI,LinearMap.injective_iff_surjective.mp hI⟩

theorem SeedDiamondRawInputs.bondiVertex_inverse_smooth
    (P : SeedDiamondRawInputs e z τ b) {u : ℝ} (hu : u ∈ P.U) (m : ℕ) :
    ContDiffAt ℝ m (Function.invFunOn P.q (P.U ×ˢ P.S)) (P.q (u,0)) := by
  let a : QuotientPoint := (u,0)
  have h0 : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have ha : a ∈ P.U ×ˢ P.S := ⟨hu,h0⟩
  have hQ := P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)
  let E : QuotientPoint ≃L[ℝ] QuotientPoint :=
    (LinearEquiv.ofBijective (fderiv ℝ P.q a).toLinearMap
      (P.bondiVertex_bijective_derivative hu)).toContinuousLinearEquiv
  have hD : HasFDerivAt P.q (E : QuotientPoint →L[ℝ] QuotientPoint) a :=
    (hQ.differentiableAt (by simp)).hasFDerivAt
  let F := hQ.toOpenPartialHomeomorph P.q hD (by simp)
  have hTar : P.q a ∈ F.target := hQ.image_mem_toOpenPartialHomeomorph_target hD (by simp)
  have hInv : F.symm (P.q a) = a := hQ.localInverse_apply_image hD (by simp)
  have hF : ContDiffAt ℝ ∞ F.symm (P.q a) := hQ.to_localInverse hD (by simp)
  apply (hF.of_le (by simp)).congr_of_eventuallyEq
  have hDom : ∀ᶠ y in 𝓝 (P.q a), F.symm y ∈ P.U ×ˢ P.S :=
    hF.continuousAt.preimage_mem_nhds ((P.open_u.prod P.open_s).mem_nhds (hInv.symm ▸ ha))
  filter_upwards [hDom,F.open_target.mem_nhds hTar] with y hy hyT
  have hy' : P.q (F.symm y) = y := F.right_inv hyT
  calc
    Function.invFunOn P.q (P.U ×ˢ P.S) y =
        Function.invFunOn P.q (P.U ×ˢ P.S) (P.q (F.symm y)) := congrArg _ hy'.symm
    _ = F.symm y := P.injective.leftInvOn_invFunOn hy

theorem SeedDiamondRawInputs.bondiVertex_radiusRatio_pos
    (P : SeedDiamondRawInputs e z τ b) {a : QuotientPoint}
    (ha : a ∈ P.U ×ˢ P.S) (hr : 0 ≤ a.2) (n : Space3) :
    0 < seedBondiRadiusRatio P.q (a,n) := by
  rcases hr.eq_or_lt with hzero | hpos
  · obtain ⟨u,r⟩ := a
    change 0 = r at hzero
    subst r
    let L := fderiv ℝ P.q (u,0)
    have hu : u ∈ P.U := ha.1
    have hR := (seedBondi_vertex_columns P hu).2.2
    have hq := (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)).differentiableAt (by simp)
    have hR₁ : HasDerivAt (fun r : ℝ => P.q (u,r)) (L (0,1)) 0 :=
      hq.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) u).prodMk (hasDerivAt_id' 0))
    have hC : DifferentiableAt ℝ (fun r : ℝ => seedBondiRadiusRatio P.q ((u,r),n)) 0 :=
      (((P.bondiRadiusRatio.1 1).contDiffAt
        ((seedAxis_region_open P.open_u P.open_s).mem_nhds ⟨ha,mem_univ _⟩)).differentiableAt_one).comp 0
          ((((hasDerivAt_const (0:ℝ) u).prodMk (hasDerivAt_id' 0)).prodMk
            (hasDerivAt_const (0:ℝ) n)).differentiableAt)
    have hR₂ : HasDerivAt (fun r : ℝ => (P.q (u,r)).2)
        (seedBondiRadiusRatio P.q ((u,0),n)) 0 := by
      apply ((hasDerivAt_id' (0:ℝ)).mul hC.hasDerivAt |>.congr_deriv (by simp)).congr_of_eventuallyEq
      filter_upwards [P.open_s.mem_nhds ha.2] with r hr
      exact P.bondiRadiusRatio.2 (u,r) ⟨hu,hr⟩ n
    have hRs : HasDerivAt (fun r : ℝ => (P.q (u,r)).2) (L (0,1)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hR₁
    rw [← hR₂.deriv,hRs.deriv]
    exact hR
  · have hQ := (P.fields.orientation a ha hpos).1
    rw [P.bondiRadiusRatio.2 a ha n] at hQ
    exact pos_of_mul_pos_right hQ hpos.le

end QG.Scalar.Laboratory
