import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarShiftCore
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace

/-! The actual weighted radial shift is a sphere gradient on the rim. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint lie movePoints polarFrame radialMap)
open QG.Canonical.Null (Bondi completeIn polarGauge tangentMix)
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private seedFluxKomarShift_onLine seedFluxKomarShift_partial seedFluxKomarShift_calculus
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarShiftCore
open private seedBondiUnit_eq seedBondiUnit_norm seedBondiUnit_smooth seedBondiUnit_fderiv
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The complete signed displacement gives a smooth angular primitive for
the weighted radial shift on the original marked rim. -/
theorem SeedDiamondRawInputs.signedGreen_seedFluxKomarShift
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {η : Four → Four},
      let v := movePoints D.g D.field (A-R) η
      polarGauge D.q D.patch η v → Bondi D v.1 →
      let r := D.rim
      let a : QuotientPoint := (0,r)
      let X := P.polarLieCoordinate η
      ∀ n : Angle,
        let p : FlatFaceRayPoint := (a,n.val)
        let Q := seedFluxKomarQ D X
        ContDiffAt ℝ 1 Q n.val ∧
        ∀ i : Axis,
          (r^2 / D.k a) * (flatRicciCutDerivative (seedSphereShift D v.1 i) p -
            2 * seedSphereShift D v.1 i p / r) = flatFaceSpherePartial Q i n.val := by
  intro D J Ret Adv hJ hRet hAdv η v hGauge hBondi r a X n p Q
  let R : FlatFaceRayPoint := ((0,1),0)
  let U : FlatFaceRayPoint := ((1,0),0)
  let α (q : FlatFaceRayPoint) := (X q).1.1
  let β (q : FlatFaceRayPoint) := (X q).1.2
  let m (q : QuotientPoint) := D.k q / q.2^2
  let d (q : QuotientPoint) := D.V q / q.2
  let L (y : Space3) :=
    fderiv ℝ m a (0,1) * (d a * α (a,y) + β (a,y)) +
      m a * (fderiv ℝ d a (0,1) * α (a,y) + fderiv ℝ β (a,y) R) -
      fderiv ℝ m a (1,0) * α (a,y) - m a * fderiv ℝ α (a,y) U
  have hRim := P.signedGreen_rimGauge hχ hz hJ hRet hAdv hGauge hBondi
  have hLie := P.signedGreen_rimLie hχ hz hJ hRet hAdv η
  have ha : a ∈ D.patch := hRim.self_of_nhds.1
  have hr : r ≠ 0 := P.rim_pos.ne'
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hXS (q : QuotientPoint) (hq : q ∈ D.patch) (y : Space3) (hy : ‖y‖ = 1) :
      ContDiffAt ℝ 2 X (q,y) := by
    have he : ContDiffAt ℝ (↑(2 : ℕ)) η (radialMap P.q q y) := hGauge.1 q hq y hy 2
    have hη : ContDiffAt ℝ (↑(2 : ℕ)) η (seedBondiParametrize P.q (q,y)) := by
      simpa only [seedBondiParametrize, seedBondiUnit_eq hy] using he
    exact P.polarLieCoordinate_smooth ⟨hq.1,hq.2.1⟩ hq.2.2
      (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) 2 hη
  have hX : ContDiffAt ℝ 2 X p := hXS a ha n.val hn
  have hα : ContDiffAt ℝ 2 α p := hX.fst.fst
  have hβ : ContDiffAt ℝ 2 β p := hX.fst.snd
  have hDα {q : FlatFaceRayPoint} (hXq : DifferentiableAt ℝ X q) (u : FlatFaceRayPoint) :
      fderiv ℝ α q u = ((fderiv ℝ X q) u).1.1 := by
    rw [show fderiv ℝ α q = _ from hXq.hasFDerivAt.fst.fst.fderiv]
    rfl
  have hDβ {q : FlatFaceRayPoint} (hXq : DifferentiableAt ℝ X q) (u : FlatFaceRayPoint) :
      fderiv ℝ β q u = ((fderiv ℝ X q) u).1.2 := by
    rw [show fderiv ℝ β q = _ from hXq.hasFDerivAt.fst.snd.fderiv]
    rfl
  have hLine : ContDiffAt ℝ 2 (fun y : Space3 => (a,y)) n.val :=
    contDiffAt_const.prodMk contDiffAt_id
  have hLc : ContDiffAt ℝ 1 L n.val := by
    have hαy := ((hα.comp n.val hLine).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
    have hβy := ((hβ.comp n.val hLine).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
    have hβry := (seedFluxKomarShift_partial hβ R).comp n.val (hLine.of_le (by norm_num))
    have hαuy := (seedFluxKomarShift_partial hα U).comp n.val (hLine.of_le (by norm_num))
    have h₁ := (contDiffAt_const (c := fderiv ℝ m a (0,1))).mul
      (((contDiffAt_const (c := d a)).mul hαy).add hβy)
    have h₂ := (contDiffAt_const (c := m a)).mul
      (((contDiffAt_const (c := fderiv ℝ d a (0,1))).mul hαy).add hβry)
    have h₃ := (contDiffAt_const (c := fderiv ℝ m a (1,0))).mul hαy
    have h₄ := (contDiffAt_const (c := m a)).mul hαuy
    exact ((h₁.add h₂).sub h₃).sub h₄
  have hQeq : Q =ᶠ[𝓝 n.val] fun y => (r^4 / D.k a) * L y := by
    have hXnear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 X q := hX.eventually (by norm_num)
    have hT : Tendsto (fun y : Space3 => (a,y)) (𝓝 n.val) (𝓝 p) := hLine.continuousAt
    filter_upwards [hT.eventually hXnear] with y hy
    have hy' := hy.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
    unfold Q seedFluxKomarQ
    change _ = (r^4 / D.k a) * L y
    unfold L
    rw [hDβ hy' R, hDα hy' U]
  refine ⟨((contDiffAt_const (c := r^4 / D.k a)).mul hLc).congr_of_eventuallyEq hQeq, ?_⟩
  intro i
  let w := flatFaceScreen n.val (axis i)
  let A : FlatFaceRayPoint := (0,w)
  let W (q : FlatFaceRayPoint) := ⟪w,(X q).2⟫_ℝ
  let S := seedSphereShift D v.1 i
  have hw : ⟪n.val,w⟫_ℝ = 0 := flatFaceScreen_normal n.val hn (axis i)
  have hW : ContDiffAt ℝ 2 W p := contDiffAt_const.inner ℝ hX.snd
  have hDW {q : FlatFaceRayPoint} (hXq : DifferentiableAt ℝ X q) (u : FlatFaceRayPoint) :
      fderiv ℝ W q u = ⟪((fderiv ℝ X q) u).2,w⟫_ℝ := by
    rw [show fderiv ℝ W q = _ from ((innerSL ℝ w).hasFDerivAt.comp q hXq.hasFDerivAt.snd).fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  have hk : ContDiffAt ℝ 1 D.k a :=
    (D.chart.2.2.1 1).2.1.contDiffAt (D.chart.1.mem_nhds ha)
  have hV := P.seedSphere_V_contDiffAt hχ hz a ha 1
  have hRadius : ContDiffAt ℝ 1 (fun q : QuotientPoint => q.2) a := contDiffAt_snd
  have hm : DifferentiableAt ℝ m a := by
    have h : ContDiffAt ℝ 1 m a := hk.div (hRadius.pow 2) (pow_ne_zero 2 hr)
    exact h.differentiableAt_one
  have hd : DifferentiableAt ℝ d a := by
    have h : ContDiffAt ℝ 1 d a := hV.div hRadius hr
    exact h.differentiableAt_one
  have hv := (P.seedSphere_signed_regular hχ hz hRet hAdv hGauge a ha n.val hn 1).1
  have hS : DifferentiableAt ℝ S p :=
    ((seedSphere_fields_contDiffAt D v.1 ha hv hV).2.2 i).differentiableAt_one
  have hAlphaMixed : fderiv ℝ (fun q => fderiv ℝ α q R) p A = 0 := by
    let γ (s : ℝ) := seedBondiUnit (n.val+s • w)
    have hPath : HasDerivAt (fun s : ℝ => n.val+s • w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add n.val
    have hn₀ : n.val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    have hγ : HasDerivAt γ w 0 := by
      have h := seedFluxKomarShift_onLine hPath (by simp)
        (seedBondiUnit_smooth hn₀ 1).differentiableAt_one
      rw [seedBondiUnit_fderiv hn₀, hn, seedBondiUnit_eq hn, inv_one, one_smul,
        flatFaceScreen, hw, zero_smul, sub_zero] at h
      exact h
    have hγ₀ : γ 0 = n.val := by simp only [γ, zero_smul, add_zero, seedBondiUnit_eq hn]
    have hA := seedFluxKomarShift_onLine ((hasDerivAt_const 0 a).prodMk hγ)
      (congrArg (fun y => (a,y)) hγ₀) (seedFluxKomarShift_partial hα R).differentiableAt_one
    have hZero : (fun s => fderiv ℝ α (a,γ s) R) =ᶠ[𝓝 0] fun _ => 0 := by
      have hp₀ : n.val + (0 : ℝ) • w ≠ 0 := by simpa only [zero_smul, add_zero] using hn₀
      filter_upwards [hPath.continuousAt.eventually_ne hp₀] with s hs
      have hNorm : ‖γ s‖ = 1 := seedBondiUnit_norm hs
      let N : Angle := ⟨γ s, mem_sphere_zero_iff_norm.mpr hNorm⟩
      rw [hDα ((hXS a ha (γ s) hNorm).differentiableAt (by norm_num)) R]
      exact (hRim.self_of_nhds.2 N).1
    exact hA.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hZero)
  have hRadial : ∀ᶠ q in 𝓝 a, fderiv ℝ W (q,n.val) R = m q * fderiv ℝ α (q,n.val) A := by
    filter_upwards [hRim] with q hq
    have hx := (hXS q hq.1 n.val hn).differentiableAt (by norm_num)
    rw [hDW hx R, hDα hx A]
    have h := (hq.2 n).2.1 i
    change q.2^2 * ⟪((fderiv ℝ X (q,n.val)) R).2,w⟫_ℝ =
      D.k q * ((fderiv ℝ X (q,n.val)) A).1.1 at h
    dsimp only [m]
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hq.1.2.2.ne'), mul_comm]
    exact h
  have hShift : ∀ᶠ q in 𝓝 a,
      S (q,n.val) = q.2^2 * (m q * (d q * fderiv ℝ α (q,n.val) A + fderiv ℝ β (q,n.val) A) -
        fderiv ℝ W (q,n.val) U) := by
    filter_upwards [hLie] with q hq
    have hx := (hXS q hq.1 n.val hn).differentiableAt (by norm_num)
    rw [hDα hx A, hDβ hx A, hDW hx U]
    have hPatch : q ∈ D.patch := hq.1
    have hξ : ContDiffAt ℝ 1 η (radialMap D.q q n.val) := hGauge.1 q hPatch n.val hn 1
    have hClock := (P.polarLieMetric_radialMixed hχ hz
      (p := (q,n.val)) hPatch hn (ξ := η) hξ (w := w) hw).2.2
    have hFrame : polarFrame D.q q n.val 0 (axis i) = polarFrame D.q q n.val 0 w := by
      unfold polarFrame
      rw [hw, zero_smul, sub_zero]
      rfl
    change -metricPair (v.1 (radialMap D.q q n.val))
      (polarFrame D.q q n.val (1,0) 0) (polarFrame D.q q n.val 0 (axis i)) = _
    rw [(hq.2 n).1, hFrame]
    change metricPair (lie D.g η (radialMap D.q q n.val))
      (polarFrame D.q q n.val (1,0) 0) (polarFrame D.q q n.val 0 w) =
        q.2^2 * ⟪((fderiv ℝ X (q,n.val)) U).2,w⟫_ℝ -
          D.k q * (d q * ((fderiv ℝ X (q,n.val)) A).1.1 + ((fderiv ℝ X (q,n.val)) A).1.2) at hClock
    rw [hClock]
    dsimp only [m]
    have hq₀ : q.2 ≠ 0 := (show 0 < q.2 from hPatch.2.2).ne'
    field_simp [hq₀]
    ring
  have hCalc := seedFluxKomarShift_calculus (r := r) (n := n.val) (w := w)
    (m := m) (d := d) (α := α) (β := β) (W := W) (S := S)
    hr hm hd hα hβ hW hS hAlphaMixed hRadial hShift
  change flatRicciCutDerivative S p - 2*S p/r = r^2 * fderiv ℝ L n.val w at hCalc
  rw [flatFaceSpherePartial_apply_screen, flatFaceRimScreenAxis_eq]
  change (r^2 / D.k a) * (flatRicciCutDerivative S p - 2*S p/r) = fderiv ℝ Q n.val w
  rw [hQeq.fderiv_eq, fderiv_const_mul hLc.differentiableAt_one, hCalc]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Laboratory
