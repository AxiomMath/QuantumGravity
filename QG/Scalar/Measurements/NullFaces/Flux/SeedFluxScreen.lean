import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPole
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance

/-! The derivative contraction of the physical and stereographic angular tensors. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null hiding tangentBlock
open QG.Canonical.Null (Bondi Diamond polarGauge tangentBlock)
open QG.Scalar.Barriers (ttproject_mul_normal ttproject_trace)
open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private standardFrame frameMatrix frameMatrix_mul_transpose pullScreen
  pullScreen_dot3 pullScreen_smul pullScreen_transpose pullScreen_TTproject
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxScreen_apply (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (A : Mat3) (i j : Axis) :
    pullScreen (frameMatrix O) A i j =
      ∑ a : Axis, ∑ b : Axis, O (axis i) a * A a b * O (axis j) b := by
  have hFrame (i j : Axis) : frameMatrix O i j = O (axis j) i := by
    change O.toLinearEquiv.toLinearMap.toMatrix standardFrame.toBasis standardFrame.toBasis i j = _
    rw [LinearMap.toMatrix_apply]
    change (standardFrame.repr _) i = _
    simp [standardFrame, EuclideanSpace.basisFun_apply, axis]
  rw [pullScreen, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hFrame, Finset.mul_sum, mul_assoc]

private def seedFluxScreen_matrix (a b : ℝ) : Mat3 :=
  !![0,0,0;0,a,b;0,b,-a]

private theorem seedFluxScreen_matrix_of_tt (O : Space3 ≃ₗᵢ[ℝ] Space3) {T : Mat3}
    (hT : TTproject (O (axis 0)) T = T) (hSym : Tᵀ = T) :
    let C := pullScreen (frameMatrix O) T
    C = seedFluxScreen_matrix (C 1 1) (C 1 2) := by
  intro C
  have hTT : TTproject (axis 0) C = C := by
    change TTproject (axis 0) (pullScreen (frameMatrix O) T) = _
    rw [← pullScreen_TTproject O, hT]
  have hCS : Cᵀ = C := by
    change (pullScreen (frameMatrix O) T)ᵀ = _
    rw [← pullScreen_transpose, hSym]
  have hn : ‖axis (0 : Axis)‖ = 1 := by simp [axis]
  have hN := ttproject_mul_normal (axis 0) hn C
  rw [hTT, show (fun i : Axis => (axis 0) i) = Pi.single 0 1 by
    ext i
    simp [axis, PiLp.single_apply, Pi.single_apply], Matrix.mulVec_single_one] at hN
  have hCol (i : Axis) : C i 0 = 0 := congrFun hN i
  have hRow (i : Axis) : C 0 i = 0 := (congrFun (congrFun hCS i) 0).trans (hCol i)
  have h21 : C 2 1 = C 1 2 := congrFun (congrFun hCS 1) 2
  have hTrace := ttproject_trace (axis 0) hn C
  rw [hTT] at hTrace
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hCol, zero_add] at hTrace
  have h22 : C 2 2 = -C 1 1 := by linarith only [hTrace]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seedFluxScreen_matrix, hCol, hRow, h21, h22]

private theorem seedFluxScreen_matrix_deriv {f g : ℝ → ℝ} {a b r : ℝ}
    (hf : HasDerivAt f a r) (hg : HasDerivAt g b r) :
    HasDerivAt (fun s => seedFluxScreen_matrix (f s) (g s)) (seedFluxScreen_matrix a b) r := by
  have hSplit (u v : ℝ) : seedFluxScreen_matrix u v =
      u • seedFluxScreen_matrix 1 0 + v • seedFluxScreen_matrix 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [seedFluxScreen_matrix]
  rw [show (fun s => seedFluxScreen_matrix (f s) (g s)) =
    (fun s => f s • seedFluxScreen_matrix 1 0 + g s • seedFluxScreen_matrix 0 1) from
      funext fun s => hSplit (f s) (g s), hSplit a b]
  exact (hf.smul_const _).add (hg.smul_const _)

private theorem seedFluxScreen_dot (a b c d : ℝ) :
    dot3 (seedFluxScreen_matrix a b) (seedFluxScreen_matrix c d) = 2 * (a*c + b*d) := by
  simp [dot3, seedFluxScreen_matrix, Fin.sum_univ_three]
  ring

private theorem seedFluxScreen_radial_data (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {v : Metric4}
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (fun q => v q i j)
      (seedRicciPhysicalPatch (P.realize hχ hz)))
    (hSym : ∀ q ∈ seedRicciPhysicalPatch (P.realize hχ hz), (v q).IsSymm)
    (hBondi : Bondi (P.realize hχ hz) v)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {r : ℝ} (hr : (0,r) ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let T (s : ℝ) := tangentBlock D v (0,s) (O (axis 0))
    let C (s : ℝ) := pullScreen (frameMatrix O) (T s)
    DifferentiableAt ℝ T r ∧
      C =ᶠ[𝓝 r] (fun s => seedFluxScreen_matrix (C s 1 1) (C s 1 2)) := by
  intro D T C
  have hn : ‖O (axis 0)‖ = 1 := by rw [O.norm_map]; simp [axis]
  have hNear : ∀ᶠ s in 𝓝 r, (0,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt (D.chart.1.mem_nhds hr)
  have hTarget (s : ℝ) (hs : (0,s) ∈ D.patch) :
      radialMap D.q (0,s) (O (axis 0)) ∈ seedRicciPhysicalPatch D :=
    (P.seedRicciPhysicalPatch_geometry hχ hz _).mpr ⟨(0,s),hs,O (axis 0),hn,rfl⟩
  have hOpen : IsOpen (seedRicciPhysicalPatch D) := by
    exact SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hV : ContDiffAt ℝ 1 v (radialMap D.q (0,r) (O (axis 0))) :=
    contDiffAt_metric_iff.mpr fun i j =>
      ((hSmooth i j).of_le (by simp)).contDiffAt (hOpen.mem_nhds (hTarget r hr))
  have hPath : ContDiffAt ℝ 1 (fun s : ℝ => (((0 : ℝ),s),O (axis 0))) r :=
    (contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const
  have hEntry (i j : Axis) : DifferentiableAt ℝ (fun s => T s i j) r := by
    have hEntry := (seedSphere_block_contDiffAt D v
      (p := ((0,r),O (axis 0))) (k := 1) hr hV i j).comp r hPath
    apply (((contDiffAt_id.pow 2).mul hEntry).differentiableAt_one).congr_of_eventuallyEq
    filter_upwards [hNear] with s hs
    have hs' : s ≠ 0 := (D.chart.2.2.2 (0,s) hs).2.1.ne'
    change T s i j = s^2 * ((s^2)⁻¹ • T s) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp
  let asMatrix : (Axis → Axis → ℝ) →L[ℝ] Mat3 :=
    ⟨(Matrix.ofLinearEquiv ℝ).toLinearMap, continuous_id.matrixOf⟩
  have hDeriv : HasDerivAt (fun s (i j : Axis) => T s i j)
      (fun i j => deriv (fun s => T s i j) r) r :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hEntry i j).hasDerivAt
  refine ⟨(asMatrix.hasFDerivAt.comp_hasDerivAt r hDeriv).differentiableAt, ?_⟩
  filter_upwards [hNear] with s hs
  have hAt := hSym _ (hTarget s hs)
  have hTS : (T s)ᵀ = T s := by
    ext i j
    simp only [T, Matrix.transpose_apply, tangentBlock, Matrix.of_apply]
    exact metricPair_comm_of_symmetric hAt _ _
  exact seedFluxScreen_matrix_of_tt O (seedSphere_tangentBlock_tt D v hs hn hAt hBondi) hTS

/-- The two independent pulled screen components pair with their radial jets
as eight times the physical tangent-block contraction. -/
theorem SeedDiamondRawInputs.signedGreen_twoGauges_pole_screen
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source},
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∀ {Xu Xv : Four → Four},
      let u := movePoints D.g D.field (A₁ - R₁) Xu
      let v := movePoints D.g D.field (A₂ - R₂) Xv
      polarGauge D.q D.patch Xu u → Bondi D u.1 →
      polarGauge D.q D.patch Xv v → Bondi D v.1 →
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim → ∀ (n : Angle) (O : Space3 ≃ₗᵢ[ℝ] Space3), O (axis 0) = n.val →
      let p := facePastArealPole 0 r
      let Y := flatRicci_chart D.q O
      let K := pullMetric Y u.1
      let L := pullMetric Y v.1
      K p 2 2 * matrixD L 1 p 2 2 + K p 2 3 * matrixD L 1 p 2 3 =
        8 * dot3 (tangentBlock D u.1 (0,r) n.val)
          (deriv (fun s => tangentBlock D v.1 (0,s) n.val) r) := by
  intro D J₁ J₂ R₁ R₂ A₁ A₂ hR₁ hA₁ hR₂ hA₂ Xu Xv u v hGaugeU hBondiU hGaugeV hBondiV r hr n O hO p Y K L
  have hp : (0,r) ∈ D.patch := ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr),hr.1⟩
  let R := frameMatrix O
  let T (m : Metric4) (s : ℝ) := tangentBlock D m (0,s) (O (axis 0))
  let C (m : Metric4) (s : ℝ) := pullScreen R (T m s)
  let B (m : Metric4) (i j : Fin 2) (s : ℝ) :=
    ∑ a : Axis, ∑ b : Axis, O (axis i.succ) a * seedSphereBlock D m ((0,s),O (axis 0)) a b * O (axis j.succ) b
  have hScale (m : Metric4) (i j : Fin 2) (s : ℝ) (hs : s ≠ 0) :
      4*s^2 * B m i j s = 4 * C m s i.succ j.succ := by
    rw [show B m i j s = pullScreen R ((s^2)⁻¹ • T m s) i.succ j.succ
      from (seedFluxScreen_apply O _ _ _).symm, pullScreen_smul, Matrix.smul_apply, smul_eq_mul]
    field_simp
    rfl
  obtain ⟨_,_,_,hUS,_,hUSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR₁ hA₁ hGaugeU
  obtain ⟨_,_,_,hVS,_,hVSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR₂ hA₂ hGaugeV
  obtain ⟨_,hUC⟩ := seedFluxScreen_radial_data P hχ hz hUS hUSym hBondiU O hp
  obtain ⟨hVT,hVC⟩ := seedFluxScreen_radial_data P hχ hz hVS hVSym hBondiV O hp
  let F := ContinuousLinearMap.mulLeftRight ℝ Mat3 Rᵀ R
  have hC : HasDerivAt (C v.1) (pullScreen R (deriv (T v.1) r)) r :=
    F.hasFDerivAt.comp_hasDerivAt r hVT.hasDerivAt
  have hEntry (i j : Axis) : HasDerivAt (fun s => C v.1 s i j)
      (pullScreen R (deriv (T v.1) r) i j) r := by
    let E : Mat3 →ₗ[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hC
  have hShape := (seedFluxScreen_matrix_deriv (hEntry 1 1) (hEntry 1 2)).congr_of_eventuallyEq hVC
  let W := pullScreen R (deriv (T v.1) r)
  have hDot : dot3 (T u.1 r) (deriv (T v.1) r) =
      2 * (C u.1 r 1 1 * W 1 1 + C u.1 r 1 2 * W 1 2) := by
    rw [← pullScreen_dot3 (frameMatrix_mul_transpose O)]
    change dot3 (C u.1 r) W = _
    have hUForm : C u.1 r = seedFluxScreen_matrix (C u.1 r 1 1) (C u.1 r 1 2) :=
      hUC.eq_of_nhds
    have hWForm : W = seedFluxScreen_matrix (W 1 1) (W 1 2) := hC.unique hShape
    conv_lhs => rw [hUForm, hWForm]
    exact seedFluxScreen_dot _ _ _ _
  obtain ⟨_,_,_,_,_,_,_,hPoleU⟩ :=
    P.signedGreen_seedFluxPole_direction hχ hz hR₁ hA₁ hGaugeU hBondiU O hp
  obtain ⟨_,_,_,_,_,_,_,hPoleV⟩ :=
    P.signedGreen_seedFluxPole_direction hχ hz hR₂ hA₂ hGaugeV hBondiV O hp
  have hValue (i j : Fin 2) : K p i.succ.succ j.succ.succ = 4 * C u.1 r i.succ j.succ :=
    (hPoleU i j).1.trans (hScale u.1 i j r hr.1.ne')
  have hNear : ∀ᶠ s in 𝓝 r, s ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds hr.1
  have hDeriv (i j : Fin 2) :
      matrixD L 1 p i.succ.succ j.succ.succ = 4 * W i.succ j.succ := by
    rw [matrixD_apply, (hPoleV i j).2]
    have hGerm : (fun s => 4*s^2 * B v.1 i j s) =ᶠ[𝓝 r] (fun s => 4 * C v.1 s i.succ j.succ) :=
      hNear.mono fun s hs => hScale v.1 i j s (ne_of_gt hs)
    exact hGerm.deriv_eq.trans ((hEntry i.succ j.succ).const_mul 4).deriv
  rw [show K p 2 2 = 4 * C u.1 r 1 1 from hValue 0 0,
    show K p 2 3 = 4 * C u.1 r 1 2 from hValue 0 1,
    show matrixD L 1 p 2 2 = 4 * W 1 1 from hDeriv 0 0,
    show matrixD L 1 p 2 3 = 4 * W 1 2 from hDeriv 0 1, ← hO]
  change _ = 8 * dot3 (T u.1 r) (deriv (T v.1) r)
  rw [hDot]
  ring

end QG.Scalar.Laboratory
