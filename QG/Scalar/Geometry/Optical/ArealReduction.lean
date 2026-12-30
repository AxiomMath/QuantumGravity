import QG.Scalar.Geometry.Optical.ArealCoordinates
import QG.Scalar.Measurements.NullFaces.Charts.FaceArealScalarWave

/-! Reduction of the three signed areal equations to the optical transport system. -/

noncomputable section
open Filter QG.ScalarModel QG.Scalar.Geometry QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

open private base from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radial_angular_comm radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private apply_direction from QG.Scalar.Geometry.Optical.ArealCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The scalar wave after the angular Einstein equation has eliminated
  the derivative of the time coefficient. -/
theorem areal_wave_reduction {K A Φ : Plane → ℝ} {a : Plane}
    (hr : a.2 ≠ 0) (hk : K a ≠ 0)
    (hK : DifferentiableAt ℝ K a) (hA : DifferentiableAt ℝ A a)
    (hΦ : ContDiffAt ℝ 2 Φ a)
    (hAng : HasDerivAt (fun s => s * A (a.1,s)) (K a) a.2)
    (hBox : box (facePastArealMetric K (K*A)) (Φ ∘ base) (facePastArealPole a.1 a.2) = 0) :
    2*(du Φ a + a.2*du (dv Φ) a) + a.2*A a*dv (dv Φ) a +
      (A a + K a)*dv Φ a = 0 := by
  rcases a with ⟨u,r⟩
  let a : Plane := (u,r)
  have hk₀ : K a ≠ 0 := hk
  have hr₀ : r ≠ 0 := hr
  let R := radialSliceDeriv Φ
  let U := angularSliceDeriv Φ
  have hR : ContDiffAt ℝ 1 R a := radialSliceDeriv_contDiffAt (m := 1) hΦ
  have hRD : DifferentiableAt ℝ R a := hR.differentiableAt (by norm_num)
  have hΦD : DifferentiableAt ℝ Φ a := hΦ.differentiableAt (by norm_num)
  have hRnear : R =ᶠ[𝓝 a] dv Φ := (hΦ.eventually (by norm_num)).mono fun b hb =>
    radialSliceDeriv_eq (hb.differentiableAt (by norm_num))
  have hE : DifferentiableAt ℝ (K*A) a := hK.mul hA
  have hKr : HasDerivAt (fun s => K (u,s)) (radialSliceDeriv K a) r := by
    rw [radialSliceDeriv_eq hK]
    exact dv_hasDerivAt hK
  have hAr : HasDerivAt (fun s => A (u,s)) (radialSliceDeriv A a) r := by
    rw [radialSliceDeriv_eq hA]
    exact dv_hasDerivAt hA
  have hEr : radialSliceDeriv (K*A) a = radialSliceDeriv K a * A a + K a * radialSliceDeriv A a :=
    (hKr.fun_mul hAr).deriv
  have hAng' : A a + r * radialSliceDeriv A a = K a := by
    have h := ((hasDerivAt_id' r).fun_mul hAr).unique hAng
    change 1 * A a + r * radialSliceDeriv A a = K a at h
    simpa only [one_mul] using h
  have hMix : radialSliceDeriv U a = du (dv Φ) a := by
    rw [radial_angular_comm hΦ,angularSliceDeriv_eq hRD]
    exact congrArg (fun D : Plane →L[ℝ] ℝ => D (1,0)) hRnear.fderiv_eq
  have hRR : radialSliceDeriv R a = dv (dv Φ) a := by
    rw [radialSliceDeriv_eq hRD]
    exact congrArg (fun D : Plane →L[ℝ] ℝ => D (0,1)) hRnear.fderiv_eq
  change box (facePastArealMetric K (K*A)) (fun p => Φ (base p)) (facePastArealPole u r) = 0 at hBox
  rw [faceAreal_scalarWave hr hK hE hk hΦ, hEr] at hBox
  change 2 / K a * radialSliceDeriv U a + (K a*A a) / (K a)^2 * radialSliceDeriv R a +
    2 / (r*K a) * U a +
      (((radialSliceDeriv K a * A a + K a * radialSliceDeriv A a) * K a -
        K a*A a*radialSliceDeriv K a) / (K a)^3 + 2*(K a*A a)/(r*(K a)^2)) * R a = 0 at hBox
  have hC : ((radialSliceDeriv K a * A a + K a * radialSliceDeriv A a) * K a -
        K a*A a*radialSliceDeriv K a) / (K a)^3 + 2*(K a*A a)/(r*(K a)^2) =
      (A a+K a)/(r*K a) := by
    have hNum : A a + K a = 2*A a + r*radialSliceDeriv A a := by linarith only [hAng']
    rw [hNum]
    field_simp [hr₀,hk₀]
    ring
  rw [hC] at hBox
  have h := congrArg (fun t : ℝ => r * K a * t) hBox
  rw [hMix,hRR,mul_zero] at h
  change r * K a * (2 / K a * du (dv Φ) a + (K a * A a) / K a^2 * dv (dv Φ) a +
    2 / (r*K a) * angularSliceDeriv Φ a + (A a+K a)/(r*K a) * radialSliceDeriv Φ a) = 0 at h
  rw [angularSliceDeriv_eq hΦD,radialSliceDeriv_eq hΦD] at h
  change r * K a * (2 / K a * du (dv Φ) a + (K a * A a) / K a^2 * dv (dv Φ) a +
    2 / (r*K a) * du Φ a + (A a+K a)/(r*K a) * dv Φ a) = 0 at h
  have he : r * K a * (2 / K a * du (dv Φ) a + (K a * A a) / K a^2 * dv (dv Φ) a +
    2 / (r*K a) * du Φ a + (A a+K a)/(r*K a) * dv Φ a) =
      2*(du Φ a + r*du (dv Φ) a) + r*A a*dv (dv Φ) a + (A a + K a)*dv Φ a := by
    field_simp [hr₀,hk₀]
    ring
  exact he ▸ h

/-- Chain rule from the signed areal fields to the three null equations. -/
theorem areal_to_null {f : Fields} {p : Plane} {J : Plane → Plane} {γ : ℝ}
    (hr : ContDiffAt ℝ 2 f.r p) (hE : ContDiffAt ℝ 1 f.E p) (hB : f.B p ≠ 0)
    (hInv : J ∘ f.areal =ᶠ[𝓝 p] id)
    {A K Φ : Plane → ℝ} (hA : A = f.A ∘ J) (hK : K = f.k ∘ J) (hΦ : Φ = f.φ ∘ J)
    (hΦ₂ : ContDiffAt ℝ 2 Φ (f.areal p))
    (hAng : HasDerivAt (fun s => s * A (p.1,s)) (K (f.areal p)) (f.r p))
    (hRad : HasDerivAt (fun s => K (p.1,s))
      (γ / 4 * f.r p * K (f.areal p) * (dv Φ (f.areal p))^2) (f.r p))
    (hWave : let a := f.areal p
        2*(du Φ a + a.2*du (dv Φ) a) + a.2*A a*dv (dv Φ) a +
          (A a + K a)*dv Φ a = 0) : f.Equations γ p := by
  let a := f.areal p
  have hJp : J a = p := hInv.eq_of_nhds
  have hKa : K a = f.k p := by rw [hK,Function.comp_apply,hJp]
  have hAa : A a = f.A p := by rw [hA,Function.comp_apply,hJp]
  have hrD := hr.differentiableAt (by norm_num)
  have hN : DifferentiableAt ℝ f.areal p := differentiableAt_fst.prodMk hrD
  have hN' : ContinuousAt f.areal p := hN.continuousAt
  have hKnear : K ∘ f.areal =ᶠ[𝓝 p] f.k := by
    filter_upwards [hInv] with s hs
    simpa only [hK,Function.comp_apply,id_eq] using congrArg f.k hs
  have hAnear : A ∘ f.areal =ᶠ[𝓝 p] f.A := by
    filter_upwards [hInv] with s hs
    simpa only [hA,Function.comp_apply,id_eq] using congrArg f.A hs
  have hΦnear : Φ ∘ f.areal =ᶠ[𝓝 p] f.φ := by
    filter_upwards [hInv] with s hs
    simpa only [hΦ,Function.comp_apply,id_eq] using congrArg f.φ hs
  have hRnear : dv Φ ∘ f.areal =ᶠ[𝓝 p] f.T := by
    have h₁ := (hΦ₂.eventually (by norm_num)).mono (fun b hb => hb.differentiableAt (by norm_num))
    filter_upwards [hN'.eventually h₁, hr.eventually (by norm_num), hΦnear.eventuallyEq_nhds,
      ((hr.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt.eventually_ne
        (show dv f.r p ≠ 0 by simpa [Fields.B, du, dv] using hB)] with s hsΦ hsr he hsB
    have hrd := hsr.differentiableAt (by norm_num)
    have hNs : DifferentiableAt ℝ f.areal s := differentiableAt_fst.prodMk hrd
    have hd := (hsΦ.hasFDerivAt.comp s hNs.hasFDerivAt).congr_of_eventuallyEq he.symm
    change dv Φ (f.areal s) = -2 * fderiv ℝ f.φ s (0,1) / f.B s
    rw [hd.fderiv]
    change dv Φ (f.areal s) = -2 * fderiv ℝ Φ (f.areal s) (fderiv ℝ f.areal s (0,1)) / f.B s
    rw [areal_fderiv hrd]
    have hScale : ((0 : ℝ), (0 : ℝ) * (f.A s / 2) - 1 * (f.B s / 2)) =
        (-(f.B s / 2)) • ((0,1) : Plane) := by simp [Prod.smul_mk]
    rw [hScale,map_smul,smul_eq_mul]
    have hBs : f.B s ≠ 0 := mul_ne_zero (by norm_num) hsB
    unfold dv
    field_simp [hBs]
  let H (b : Plane) := Φ b + b.2 * dv Φ b
  have hHnear : H ∘ f.areal =ᶠ[𝓝 p] f.H := by
    filter_upwards [hΦnear,hRnear] with s hφ hR
    change Φ (f.areal s) = f.φ s at hφ
    change dv Φ (f.areal s) = f.T s at hR
    change Φ (f.areal s) + f.r s * dv Φ (f.areal s) = f.φ s + f.r s * f.T s
    rw [hφ,hR]
  have hLine : Tendsto (fun v => (p.1,v)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hRv : HasDerivAt (fun v => f.r (p.1,v)) (-f.B p / 2) p.2 := by
    convert dv_hasDerivAt hrD using 1
    simp [Fields.B]
  have hAngNull : HasDerivAt (fun v => f.r (p.1,v) * f.A (p.1,v))
      (K a * (-f.B p / 2)) p.2 := by
    apply (hAng.comp p.2 hRv).congr_of_eventuallyEq
    filter_upwards [hAnear.comp_tendsto hLine] with v hv
    change A (p.1,f.r (p.1,v)) = f.A (p.1,v) at hv
    change f.r (p.1,v) * f.A (p.1,v) = f.r (p.1,v) * A (p.1,f.r (p.1,v))
    rw [hv]
  have hRadNull : HasDerivAt (fun v => f.k (p.1,v))
      ((γ/4 * f.r p * K a * (dv Φ a)^2) * (-f.B p / 2)) p.2 :=
    by
      apply (hRad.comp p.2 hRv).congr_of_eventuallyEq
      exact (hKnear.comp_tendsto hLine).symm
  have hΦD := hΦ₂.differentiableAt (by norm_num)
  have hDv : DifferentiableAt ℝ (dv Φ) a :=
    ((hΦ₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hHD : DifferentiableAt ℝ H a := hΦD.add (differentiableAt_snd.mul hDv)
  have hHdu : du H a = du Φ a + a.2 * du (dv Φ) a := by
    exact ((du_hasDerivAt hΦD).add ((hasDerivAt_const a.1 a.2).fun_mul (du_hasDerivAt hDv))).unique
      (du_hasDerivAt hHD) |>.symm.trans (by ring)
  have hHdv : dv H a = 2 * dv Φ a + a.2 * dv (dv Φ) a := by
    exact ((dv_hasDerivAt hΦD).add ((hasDerivAt_id' a.2).fun_mul (dv_hasDerivAt hDv))).unique
      (dv_hasDerivAt hHD) |>.symm.trans (by ring)
  have hWaveNull : du f.H p = du H a + f.A p / 2 * dv H a := by
    have hd := (hHD.hasFDerivAt.comp p hN.hasFDerivAt).congr_of_eventuallyEq hHnear.symm
    unfold du
    rw [hd.fderiv]
    change fderiv ℝ H a (fderiv ℝ f.areal p (1,0)) = _
    rw [areal_fderiv hrD,apply_direction]
    simp [dv]
  have hRT : dv Φ a = f.T p := hRnear.eq_of_nhds
  have hD := hr.fderiv_right (m := 1) (by norm_num)
  have hAD : DifferentiableAt ℝ f.A p := by
    unfold Fields.A du
    exact (differentiableAt_const _).mul ((hD.clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hBD : ContDiffAt ℝ 1 f.B p := by
    unfold Fields.B dv
    exact contDiffAt_const.mul (hD.clm_apply contDiffAt_const)
  have hKD : DifferentiableAt ℝ f.k p := (hE.div hBD hB).differentiableAt (by norm_num)
  have hAngVal : dv (f.r * f.A) p = K a * (-f.B p / 2) :=
    (dv_hasDerivAt (hrD.mul hAD)).unique hAngNull
  have hRadVal : dv f.k p = (γ/4 * f.r p * K a * (dv Φ a)^2) * (-f.B p / 2) :=
    (dv_hasDerivAt hKD).unique hRadNull
  refine ⟨?_,?_,?_⟩
  · rw [hAngVal,hKa,Fields.k]
    field_simp [hB]
  · rw [hRadVal,hKa,hRT,Fields.k]
    field_simp [hB]
    ring
  · rw [hWaveNull,hHdu,hHdv,← hAa,← hKa,← hRT]
    linear_combination hWave / 2

end QG.Scalar.Geometry.Optical
