import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShear
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge

/-! The two original `rawEven` components on the actual rim displacement. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap Harmonics ModeIndex
  angular polarA readScalar)
open QG.Canonical.Null (Bondi completeIn polarGauge polarB polarC polarG rawEven φr φu)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatRicci_readScalar_linear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedPolarLie_quotientLinear (L : QuotientPoint →L[ℝ] ℝ) (v : QuotientPoint) :
    L v = v.1*L (1,0) + v.2*L (0,1) := by
  conv_lhs =>
    rw [show v = v.1 • ((1,0) : QuotientPoint) + v.2 • ((0,1) : QuotientPoint) by ext <;> simp]
  rw [map_add,map_smul,map_smul]
  rfl

private theorem seedPolarLie_sectionDeriv {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (hf : DifferentiableAt ℝ f a) :
    fderiv ℝ f a (1,0) = deriv (fun u => f (u,a.2)) a.1 ∧
    fderiv ℝ f a (0,1) = deriv (fun r => f (a.1,r)) a.2 := by
  have ht : HasDerivAt (fun u : ℝ => (u,a.2)) (1,0) a.1 :=
    (hasDerivAt_id' a.1).prodMk (hasDerivAt_const _ _)
  have hr : HasDerivAt (fun r : ℝ => (a.1,r)) (0,1) a.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' a.2)
  exact ⟨(hf.hasFDerivAt.comp_hasDerivAt a.1 ht).deriv.symm,
    (hf.hasFDerivAt.comp_hasDerivAt a.2 hr).deriv.symm⟩

theorem SeedDiamondRawInputs.signedGreen_rimRaw
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := ScalarModel.Null.movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      let X := P.polarLieCoordinate ξ
      let a : QuotientPoint := (0,D.rim)
      rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec
        ![seedPolarLieY H j X a,seedPolarLieAlpha H j X a] := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj X a
  let r := D.rim
  have hCollar := (P.signedGreen_rimLie hχ hz hJ hR hA ξ).self_of_nhds
  have ha : a ∈ D.patch := hCollar.1
  have hBg := (P.signedGreen_rimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j hj).self_of_nhds
  obtain ⟨_,_,_,_,_,hSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hξ (n : Angle) := hGauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1 (fun n => hξ n) n
  have hS (n : Angle) : (v.1 (radialMap D.q a n.val)).IsSymm :=
    hSym _ ((P.seedRicciPhysicalPatch_geometry hχ hz _).mpr
      ⟨a,ha,n.val,mem_sphere_zero_iff_norm.mp n.property,rfl⟩)
  have hRaw₀ := P.polarLie_rawShear hχ hz ha H j hj ξ v
    (fun n => ⟨hξ n,(hCollar.2 n).1,hS n⟩)
  have hφ := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt_one
  have hφr : fderiv ℝ D.φ a (0,1) = φr D r := (seedPolarLie_sectionDeriv hφ).2
  have hφu : fderiv ℝ D.φ a (1,0) = φu D r := (seedPolarLie_sectionDeriv hφ).1
  have hPoint (n : Angle) : v.2 (radialMap D.q a n.val) =
      φu D r*(X (a,n.val)).1.1 + φr D r*(X (a,n.val)).1.2 := by
    rw [show v.2 (radialMap D.q a n.val) = _ from (hCollar.2 n).2,
      P.polarLieScalar_variation hχ hz (p := (a,n.val)) ha (mem_sphere_zero_iff_norm.mp n.property) ξ]
    change fderiv ℝ D.φ a (X (a,n.val)).1 = _
    rw [seedPolarLie_quotientLinear,hφr,hφu]
    ring
  have hα (n : Angle) : ContinuousAt (fun y => (X (a,y)).1.1) n.val :=
    ((hX n).fst.fst.continuousAt.comp (f := fun y : Space3 => (a,y))
      (continuous_const.prodMk continuous_id).continuousAt)
  have hβ (n : Angle) : ContinuousAt (fun y => (X (a,y)).1.2) n.val :=
    ((hX n).fst.snd.continuousAt.comp (f := fun y : Space3 => (a,y))
      (continuous_const.prodMk continuous_id).continuousAt)
  have hRead := flatRicci_readScalar_linear H j hα hβ (φu D r) (φr D r)
  have hScalar : readScalar H j (fun n => v.2 (radialMap D.q a n)) =
      φu D r*seedPolarLieAlpha H j X a + φr D r*seedPolarLieBeta H j X a := by
    refine Eq.trans ?_ hRead
    unfold readScalar
    exact integral_congr_ae (.of_forall fun n => congrArg (· * H.atMode j n.val) (hPoint n))
  apply funext
  rw [Fin.forall_fin_two]
  constructor
  · rw [hRaw₀]
    simp [a,X,polarB,polarC,polarG,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change r * readScalar H j (fun n => v.2 (radialMap D.q a n)) = _
    rw [hScalar]
    have hBeta : seedPolarLieBeta H j X a = angular j*r*seedPolarLieY H j X a/2 := hBg.2.2.2
    rw [hBeta]
    simp [polarB,polarC,polarG,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring

end QG.Scalar.Laboratory
