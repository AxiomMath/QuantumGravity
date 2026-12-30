import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimCollar

/-! The physical rim displacement in the original Bondi coordinates. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame lie)
open QG.Canonical.Null (Diamond)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_norm seedBondiUnit_eq seedBondiParam_smooth seedBondiParam_fderiv
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private seedBondi_range_eventually from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCubic

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The lift scales the tangent angular coefficient to match the
normalization of the redundant sphere variable away from the unit sphere. -/
def SeedDiamondRawInputs.polarLieCoordinate (P : SeedDiamondRawInputs e z τ b)
    (ξ : Four → Four) (p : FlatFaceRayPoint) : FlatFaceRayPoint :=
  let V := seedBondiParametrize P.q p
  let X := fderiv ℝ P.bondiReadPoint V (ξ V)
  (X.1,‖p.2‖ • X.2)

private theorem SeedDiamondRawInputs.polarLie_readInverse (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2) {n : Space3} (hn : ‖n‖ = 1) :
    seedBondiParametrize P.q ∘ P.bondiReadPoint =ᶠ[𝓝 (radialMap P.q a n)] id := by
  let p := radialMap P.q a n
  let f (y : Four) := (y.1,‖y.2‖)
  have hρ := (P.fields.orientation a ha hr).1
  have hNorm : ‖p.2‖ = (P.q a).2 := by
    simp [p,radialMap,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hn]
  have hf : f p = P.q a := by change (p.1,‖p.2‖) = _; rw [hNorm]; rfl
  have hRange : ∀ᶠ y in 𝓝 p, f y ∈ P.q '' (P.U ×ˢ P.S) :=
    (show Continuous f from continuous_fst.prodMk continuous_snd.norm).continuousAt.preimage_mem_nhds
      (hf.symm ▸ seedBondi_range_eventually P ha hr)
  have hPos : ∀ᶠ y : Four in 𝓝 p, 0 < ‖y.2‖ :=
    continuous_snd.norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hNorm.symm ▸ hρ))
  filter_upwards [hRange,hPos] with y hy hyPos
  obtain ⟨A,hA,hAy⟩ := hy
  have hn' := seedBondiUnit_norm (norm_ne_zero_iff.mp hyPos.ne')
  have hRead : P.bondiReadPoint y = (A,seedBondiUnit y.2) := by
    change (Function.invFunOn P.q (P.U ×ˢ P.S) (f y),seedBondiUnit y.2) = _
    rw [← hAy,P.injective.leftInvOn_invFunOn hA]
  change seedBondiParametrize P.q (P.bondiReadPoint y) = y
  rw [hRead]
  change radialMap P.q A (seedBondiUnit (seedBondiUnit y.2)) = y
  rw [seedBondiUnit_eq hn']
  simp [radialMap,hAy,f,seedBondiUnit,smul_smul,mul_inv_cancel₀ hyPos.ne']

theorem SeedDiamondRawInputs.polarLieCoordinate_smooth (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2) {n : Space3} (hn : n ≠ 0)
    {ξ : Four → Four} (m : ℕ)
    (hξ : ContDiffAt ℝ m ξ (seedBondiParametrize P.q (a,n))) :
    ContDiffAt ℝ m (P.polarLieCoordinate ξ) (a,n) := by
  let V := seedBondiParametrize P.q
  let p : FlatFaceRayPoint := (a,n)
  have hq := (contDiffOn_infty.mp P.smooth m).contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)
  have hV : ContDiffAt ℝ m V p := seedBondiParam_smooth hq hn
  have hR : ContDiffAt ℝ (m+1 : ℕ) P.bondiReadPoint (V p) :=
    P.bondiReadPoint_smooth ha hr (seedBondiUnit_norm hn) (m+1)
  have hL := ((hR.fderiv_right (m := m) (by norm_cast)).comp p hV).clm_apply (hξ.comp p hV)
  exact hL.fst.prodMk ((contDiffAt_snd.norm ℝ hn).smul hL.snd)

theorem SeedDiamondRawInputs.polarLieCoordinate_tangent (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2) {n : Space3} (hn : n ≠ 0)
    (ξ : Four → Four) :
    ⟪seedBondiUnit n,(P.polarLieCoordinate ξ (a,n)).2⟫_ℝ = 0 := by
  let N := seedBondiUnit n
  let V := radialMap P.q a N
  let R := Prod.snd ∘ P.bondiReadPoint
  have hN := seedBondiUnit_norm hn
  have hRead : R V = N := congrArg Prod.snd (P.bondiReadPoint_eq ha hr hN)
  have hR := (P.bondiReadPoint_smooth ha hr hN 1).differentiableAt_one
  have hV : V.2 ≠ 0 := by
    change (P.q a).2 • N ≠ 0
    exact smul_ne_zero (P.fields.orientation a ha hr).1.ne'
      (norm_ne_zero_iff.mp (hN.trans_ne one_ne_zero))
  have hOne : (fun w : Four => ‖R w‖^2) =ᶠ[𝓝 V] fun _ => (1 : ℝ) := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hV)] with w hw
    change ‖seedBondiUnit w.2‖^2 = 1
    rw [seedBondiUnit_norm hw,one_pow]
  have hDiff : DifferentiableAt ℝ R V := hR.snd
  have hChain : fderiv ℝ (fun w : Four => ‖R w‖^2) V (ξ V) =
      2 * ⟪N,(fderiv ℝ P.bondiReadPoint V (ξ V)).2⟫_ℝ := by
    change fderiv ℝ ((fun w : Space3 => ‖w‖^2) ∘ R) V (ξ V) = _
    rw [fderiv_comp V (hasStrictFDerivAt_norm_sq (R V)).differentiableAt hDiff,
      ContinuousLinearMap.comp_apply,fderiv_norm_sq_apply,hRead]
    change (2 • innerSL ℝ N) (fderiv ℝ R V (ξ V)) = _
    rw [show fderiv ℝ R V = _ from hR.hasFDerivAt.snd.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change 2 • ⟪N,(fderiv ℝ P.bondiReadPoint V (ξ V)).2⟫_ℝ = _
    rw [two_smul, two_mul]
  rw [hOne.fderiv_eq,fderiv_const_apply] at hChain
  have hInner : ⟪N,(fderiv ℝ P.bondiReadPoint V (ξ V)).2⟫_ℝ = 0 :=
    (mul_eq_zero.mp hChain.symm).resolve_left two_ne_zero
  change ⟪N,‖n‖ • (fderiv ℝ P.bondiReadPoint V (ξ V)).2⟫_ℝ = 0
  rw [real_inner_smul_right,hInner,mul_zero]

theorem SeedDiamondRawInputs.polarLieCoordinate_push (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2) {n : Space3} (hn : n ≠ 0)
    (ξ : Four → Four) :
    fderiv ℝ (seedBondiParametrize P.q) (a,n) (P.polarLieCoordinate ξ (a,n)) =
      ξ (seedBondiParametrize P.q (a,n)) := by
  let N := seedBondiUnit n
  let V := radialMap P.q a N
  let R := fderiv ℝ P.bondiReadPoint V (ξ V)
  have hN := seedBondiUnit_norm hn
  have hRead : P.bondiReadPoint V = (a,N) := P.bondiReadPoint_eq ha hr hN
  have hqs : ContDiffAt ℝ 1 P.q a :=
    (contDiffOn_infty.mp P.smooth 1).contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)
  have hq := hqs.differentiableAt_one
  have hN₀ : N ≠ 0 := norm_ne_zero_iff.mp (hN.trans_ne one_ne_zero)
  have hV : DifferentiableAt ℝ (seedBondiParametrize P.q) (P.bondiReadPoint V) := by
    rw [hRead]
    exact (seedBondiParam_smooth (p := (a,N)) hqs hN₀).differentiableAt_one
  have hR := (P.bondiReadPoint_smooth ha hr hN 1).differentiableAt_one
  have h := congrArg (fun L : Four →L[ℝ] Four => L (ξ V)) (P.polarLie_readInverse ha hr hN).fderiv_eq
  have hPush : fderiv ℝ (seedBondiParametrize P.q) (a,N) R = ξ V := by
    rw [fderiv_comp V hV hR,ContinuousLinearMap.comp_apply,fderiv_id,ContinuousLinearMap.id_apply,
      hRead] at h
    exact h
  have h' : seedBondiUnit N = N := seedBondiUnit_eq hN
  rw [seedBondiParam_fderiv (p := (a,N)) hq hN₀ R.1 R.2,
    h',hN,inv_one,one_smul] at hPush
  change fderiv ℝ (seedBondiParametrize P.q) (a,n) (R.1,‖n‖ • R.2) = ξ V
  rw [seedBondiParam_fderiv (p := (a,n)) hq hn,smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul]
  exact hPush

end QG.Scalar.Laboratory
