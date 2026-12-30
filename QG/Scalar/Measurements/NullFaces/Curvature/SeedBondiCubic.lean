import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiVertexChart

/-! The curved correction has a signed Cartesian first-jet coefficient. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedBondiPhysicalRay (q : QuotientPoint → QuotientPoint) (p : FlatFaceRayPoint) :
    FlatFaceRayPoint := (((q p.1).1 + (q p.1).2,(q p.1).2),p.2)

def SeedDiamondRawInputs.bondiCubicCore (P : SeedDiamondRawInputs e z τ b)
    (H : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : Four :=
  let a := Function.invFunOn P.q (P.U ×ˢ P.S) (p.1.1-p.1.2,p.1.2)
  (seedBondiRadiusRatio P.q (a,p.2))⁻¹ ^ 3 •
    seedBondiCorrectionCore P.q P.fields.k H (a,p.2)

private theorem seedBondi_physicalRay_smooth (P : SeedDiamondRawInputs e z τ b)
    (m : ℕ) : ContDiffOn ℝ m (seedBondiPhysicalRay P.q) (seedAxis_region P.U P.S) := by
  have hQ := (contDiffOn_infty.mp P.smooth m).comp contDiffOn_fst
    (fun (p : FlatFaceRayPoint) hp => (show p ∈ seedAxis_region P.U P.S from hp).1)
  exact ((hQ.fst.add hQ.snd).prodMk hQ.snd).prodMk contDiffOn_snd

theorem SeedDiamondRawInputs.bondiCubicCore_smooth
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 ≤ a.2) (n : Space3) (m : ℕ) :
    ContDiffAt ℝ m (P.bondiCubicCore H) (seedBondiPhysicalRay P.q (a,n)) := by
  let p := seedBondiPhysicalRay P.q (a,n)
  let f (p : FlatFaceRayPoint) : QuotientPoint := (p.1.1-p.1.2,p.1.2)
  let E (p : FlatFaceRayPoint) : FlatFaceRayPoint :=
    (Function.invFunOn P.q (P.U ×ˢ P.S) (f p),p.2)
  have hf : f p = P.q a := by simp [f,p,seedBondiPhysicalRay]
  have hI : ContDiffAt ℝ m (Function.invFunOn P.q (P.U ×ˢ P.S)) (f p) := by
    rw [hf]
    rcases hr.eq_or_lt with hzero | hpos
    · obtain ⟨u,r⟩ := a
      change 0 = r at hzero
      subst r
      exact P.bondiVertex_inverse_smooth ha.1 m
    · exact P.bondiChart_inverse_smooth ha hpos m
  have hE : ContDiffAt ℝ m E p :=
    (hI.comp p ((contDiffAt_fst.fst.sub contDiffAt_fst.snd).prodMk contDiffAt_fst.snd)).prodMk
      contDiffAt_snd
  have he : E p = (a,n) := by
    change (Function.invFunOn P.q (P.U ×ˢ P.S) (f p),n) = (a,n)
    rw [hf,P.injective.leftInvOn_invFunOn ha]
  have hN : E p ∈ seedAxis_region P.U P.S := he.symm ▸ ⟨ha,mem_univ _⟩
  have hO := (seedAxis_region_open P.open_u P.open_s).mem_nhds hN
  have hRatio : seedBondiRadiusRatio P.q (E p) ≠ 0 := by
    rw [he]
    exact (P.bondiVertex_radiusRatio_pos ha hr n).ne'
  exact ((((P.bondiRadiusRatio.1 m).contDiffAt hO).comp p hE).inv hRatio |>.pow 3).smul
    (((P.bondiCorrectionCore_smooth hH m).contDiffAt hO).comp p hE)

private theorem seedBondi_range_eventually
    (P : SeedDiamondRawInputs e z τ b) {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S)
    (hr : 0 < a.2) : ∀ᶠ y in 𝓝 (P.q a), y ∈ P.q '' (P.U ×ˢ P.S) := by
  have hQ := P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)
  let E : QuotientPoint ≃L[ℝ] QuotientPoint :=
    (LinearEquiv.ofBijective (fderiv ℝ P.q a).toLinearMap
      (P.bondiChart_bijective_derivative ha hr)).toContinuousLinearEquiv
  have hD : HasFDerivAt P.q (E : QuotientPoint →L[ℝ] QuotientPoint) a :=
    (hQ.differentiableAt (by simp)).hasFDerivAt
  let F := hQ.toOpenPartialHomeomorph P.q hD (by simp)
  have hTar : P.q a ∈ F.target := hQ.image_mem_toOpenPartialHomeomorph_target hD (by simp)
  have hInv : F.symm (P.q a) = a := hQ.localInverse_apply_image hD (by simp)
  have hF : ContDiffAt ℝ ∞ F.symm (P.q a) := hQ.to_localInverse hD (by simp)
  have hDom : ∀ᶠ y in 𝓝 (P.q a), F.symm y ∈ P.U ×ˢ P.S :=
    hF.continuousAt.preimage_mem_nhds ((P.open_u.prod P.open_s).mem_nhds (hInv.symm ▸ ha))
  filter_upwards [hDom,F.open_target.mem_nhds hTar] with y hy hyT
  exact ⟨F.symm y,hy,F.right_inv hyT⟩

private theorem seedBondi_eq_cubic_eventually
    (P : SeedDiamondRawInputs e z τ b) (H : FlatFaceRayPoint → Tensor)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) :
    P.bondiCorrection H =ᶠ[𝓝 (radialMap P.q a n)] flatFaceCartesianCubic (P.bondiCubicCore H) := by
  let p := radialMap P.q a n
  let f (y : Four) := (y.1,‖y.2‖)
  have hρ := (P.fields.orientation a ha hr).1
  have hNorm : ‖p.2‖ = (P.q a).2 := by
    simp [p,radialMap,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hn]
  have hf : f p = P.q a := by change (p.1,‖p.2‖) = _; rw [hNorm]; rfl
  have hRange : ∀ᶠ y in 𝓝 p, f y ∈ P.q '' (P.U ×ˢ P.S) :=
    (show Continuous f from continuous_fst.prodMk continuous_snd.norm).continuousAt.preimage_mem_nhds
      (hf.symm ▸ seedBondi_range_eventually P ha hr)
  have hNormPos : ∀ᶠ y : Four in 𝓝 p, 0 < ‖y.2‖ :=
    continuous_snd.norm.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hNorm.symm ▸ hρ))
  filter_upwards [hRange,hNormPos] with y hy hyPos
  obtain ⟨A,hA,hAy⟩ := hy
  let N : Space3 := ‖y.2‖⁻¹ • y.2
  let ρ := seedBondiRadiusRatio P.q (A,N)
  have hR : ‖y.2‖ = A.2 * ρ := by
    change (f y).2 = _
    rw [← hAy]
    exact P.bondiRadiusRatio.2 A hA N
  have hρ₀ : ρ ≠ 0 := by
    intro hzero
    rw [hR,hzero,mul_zero] at hyPos
    exact lt_irrefl _ hyPos
  have hY : P.bondiReadPoint y = (A,N) := by
    change (Function.invFunOn P.q (P.U ×ˢ P.S) (f y),N) = _
    rw [← hAy,P.injective.leftInvOn_invFunOn hA]
  have hRead : P.bondiCubicCore H (flatFaceCartesianToRay y) =
      ρ⁻¹ ^ 3 • seedBondiCorrectionCore P.q P.fields.k H (A,N) := by
    simp only [SeedDiamondRawInputs.bondiCubicCore,flatFaceCartesianToRay,add_sub_cancel_right]
    change (seedBondiRadiusRatio P.q (Function.invFunOn P.q (P.U ×ˢ P.S) (f y),N))⁻¹ ^ 3 •
      seedBondiCorrectionCore P.q P.fields.k H (Function.invFunOn P.q (P.U ×ˢ P.S) (f y),N) = _
    rw [← hAy,P.injective.leftInvOn_invFunOn hA]
  rw [SeedDiamondRawInputs.bondiCorrection,hY,flatFaceCartesianCubic,hRead,smul_smul,hR,mul_pow]
  congr 1
  field_simp

theorem SeedDiamondRawInputs.bondiCorrection_fderiv_scaled
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) (w : Four) :
    fderiv ℝ (P.bondiCorrection H) (radialMap P.q a n) w =
      a.2^2 • (seedBondiRadiusRatio P.q (a,n)^2 • flatFaceCubicJet
        (P.bondiCubicCore H) (seedBondiPhysicalRay P.q (a,n)) w) := by
  have hE := (seedBondi_eq_cubic_eventually P H ha hr hn).fderiv_eq (𝕜 := ℝ)
  have hQ := (P.fields.orientation a ha hr).1
  have hW := (P.bondiCubicCore_smooth hH ha hr.le n 1).differentiableAt_one
  have hP : radialMap P.q a n = ((P.q a).1+(P.q a).2-(P.q a).2,(P.q a).2 • n) := by
    simp [radialMap]
  rw [hE,hP]
  have h := flatFaceCartesianCubic_fderiv_ray hQ hn hW w
  change _ = (P.q a).2^2 • flatFaceCubicJet (P.bondiCubicCore H)
    (seedBondiPhysicalRay P.q (a,n)) w at h
  rw [h,smul_smul]
  have hRadius : (P.q a).2^2 = a.2^2 * seedBondiRadiusRatio P.q (a,n)^2 := by
    rw [P.bondiRadiusRatio.2 a ha n,mul_pow]
  exact congrArg (fun s : ℝ => s • flatFaceCubicJet (P.bondiCubicCore H)
    (seedBondiPhysicalRay P.q (a,n)) w) hRadius

end QG.Scalar.Laboratory
