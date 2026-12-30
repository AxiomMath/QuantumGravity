import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegralDefs
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarShift
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarReadDefs
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge

/-! Integration by parts for the geometric Komar cut on the marked sphere. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints radialMap)
open QG.Canonical.Null (Bondi completeIn polarGauge)
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private seedPolarLie_divergence from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge
open private seedBondiUnit_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1600000

private def seedFluxKomarCorrection
    (V : Axis → Space3 → ℝ) (f : Space3 → ℝ) (y : Space3) : ℝ :=
  flatFaceSphereDiv V y * f y + ∑ i : Axis, V i y * flatFaceSpherePartial f i y

private theorem seedFluxKomarCorrection_integral
    {V : Axis → Space3 → ℝ} {f : Space3 → ℝ}
    (hV : ∀ i : Axis, ∀ n : Angle, ContDiffAt ℝ 1 (V i) n.val)
    (hf : ∀ n : Angle, ContDiffAt ℝ 1 f n.val) :
    (∀ n : Angle, ContinuousAt (flatFaceSphereDiv V) n.val) ∧
    Integrable (fun n : Angle => seedFluxKomarCorrection V f n.val) solid ∧
    (∫ n : Angle, seedFluxKomarCorrection V f n.val ∂solid) = 0 := by
  let U : Set Space3 := {y | ContDiffAt ℝ 1 f y} ∩ ⋂ i : Axis, {y | ContDiffAt ℝ 1 (V i) y}
  have hOpen (g : Space3 → ℝ) : IsOpen {y | ContDiffAt ℝ 1 g y} :=
    isOpen_iff_mem_nhds.mpr fun _ hy => (show ContDiffAt ℝ 1 g _ from hy).eventually (by simp)
  have hU : IsOpen U := (hOpen f).inter (isOpen_iInter_of_finite fun i => hOpen (V i))
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun y hy =>
    ⟨hf ⟨y,hy⟩, mem_iInter.mpr fun i => hV i ⟨y,hy⟩⟩
  have hF : ContDiffOn ℝ 1 f U := fun y hy =>
    (show ContDiffAt ℝ 1 f y from hy.1).contDiffWithinAt
  have hW (i : Axis) : ContDiffOn ℝ 1 (V i) U := fun _ hy =>
    (show ContDiffAt ℝ 1 (V i) _ from mem_iInter.mp hy.2 i).contDiffWithinAt
  have hUAt (n : Angle) := hU.mem_nhds (hSphere n.property)
  have hDiv (n : Angle) : ContinuousAt (flatFaceSphereDiv V) n.val :=
    ((flatFaceSphereDiv_smoothOn hU (k := 0) hW).contDiffAt (hUAt n)).continuousAt
  have hLeft : Integrable (fun n : Angle => flatFaceSphereDiv V n.val * f n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n => (hDiv n).mul (hf n).continuousAt
  have hRightOn : ContDiffOn ℝ 0 (fun y => ∑ i : Axis, V i y * flatFaceSpherePartial f i y) U :=
    ContDiffOn.sum fun i _ =>
      ((hW i).of_le (by simp)).mul (flatFaceSpherePartial_smoothOn hU (m := 0) hF i)
  have hRight :
      Integrable (fun n : Angle => ∑ i : Axis, V i n.val * flatFaceSpherePartial f i n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (hRightOn.contDiffAt (hUAt n)).continuousAt
  refine ⟨hDiv, hLeft.add hRight, ?_⟩
  unfold seedFluxKomarCorrection
  rw [integral_add hLeft hRight, flatFaceSphereDiv_adjoint hU hSphere hW hF, neg_add_cancel]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- For two complete signed Green moves, the solid-angle integral of the
geometric Komar rim term is the pairing with the two scalar Komar reads. -/
theorem SeedDiamondRawInputs.signedGreen_seedFluxKomarIntegral
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let u := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ u → Bondi D u.1 →
      ∀ {J' R' A' : Source}, completeIn D J' → Green c D.g D.field D.slab J' R' true →
        Green c D.g D.field D.slab J' A' false → ∀ {η : Four → Four},
        let v := movePoints D.g D.field (A'-R') η
        polarGauge D.q D.patch η v → Bondi D v.1 →
        let a : QuotientPoint := (0,D.rim)
        let X := P.polarLieCoordinate ξ
        let Y := P.polarLieCoordinate η
        (∫ n : Angle, seedFluxKomarRim D v X n.val ∂solid) =
          ∫ n : Angle, (X (a,n.val)).1.1 * seedFluxKomarReadA D v n.val +
            (X (a,n.val)).1.2 * seedFluxKomarReadB D v Y n.val ∂solid := by
  intro D J R A hJ hR hA ξ u hGauge hBondi J' R' A' hJ' hR' hA' η v hGauge' hBondi' a X Y
  let r := D.rim
  let α (y : Space3) := (X (a,y)).1.1
  let β (y : Space3) := (X (a,y)).1.2
  let Z (i : Axis) (y : Space3) := (X (a,y)).2 i
  let m (i : Axis) (y : Space3) := seedSphereShift D v.1 i (a,y)
  let Q := seedFluxKomarQ D Y
  let readPair (y : Space3) := α y * seedFluxKomarReadA D v y + β y * seedFluxKomarReadB D v Y y
  have hRim := (P.signedGreen_rimGauge hχ hz hJ hR hA hGauge hBondi).self_of_nhds
  have ha : a ∈ D.patch := hRim.1
  have hr : 0 < r := ha.2.2
  have hX (n : Angle) : ContDiffAt ℝ 1 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 1
      (fun n => hGauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1) n
  have hLine (n : Angle) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n.val :=
    contDiffAt_const.prodMk contDiffAt_id
  have hXcut (n : Angle) := (hX n).comp n.val (hLine n)
  have hα (n : Angle) : ContDiffAt ℝ 1 α n.val := (hXcut n).fst.fst
  have hZ (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (Z i) n.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n.val (hXcut n).snd
  have hβ (n : Angle) : 2 * β n.val = -r * flatFaceSphereDiv Z n.val := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hT : ⟪n.val,(X (a,n.val)).2⟫_ℝ = 0 := by
      simpa only [seedBondiUnit_eq hn] using
        P.polarLieCoordinate_tangent ⟨ha.1,ha.2.1⟩ hr
          (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) ξ
    rw [← seedPolarLie_divergence hn (hX n).differentiableAt_one hT]
    exact (hRim.2 n).2.2
  have hShift := P.signedGreen_seedFluxKomarShift hχ hz hJ' hR' hA' hGauge' hBondi'
  have hQ (n : Angle) : ContDiffAt ℝ 1 Q n.val := (hShift n).1
  have hReg (n : Angle) := P.seedSphere_signed_regular hχ hz hR' hA' hGauge'
    a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) (k := 1) ha (hReg n).1
    (P.seedSphere_V_contDiffAt hχ hz a ha 1)
  have hm (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (m i) n.val :=
    ((hFields n).2.2 i).comp n.val (hLine n)
  obtain ⟨hmDiv,hmInt,hmZero⟩ := seedFluxKomarCorrection_integral hm hα
  obtain ⟨_,hZInt,hZZero⟩ := seedFluxKomarCorrection_integral hZ hQ
  have hRead : Integrable (fun n : Angle => readPair n.val) solid := by
    apply flatFace_integrableSphere_of_continuousAt
    intro n
    have hL := ((hFields n).1.comp n.val (hLine n)).continuousAt
    have hw := ((hFields n).2.1.comp n.val (hLine n)).continuousAt
    have hMap : Continuous (radialMap D.q a) := by
      have hScale : Continuous (fun y : Space3 => (D.q a).2 • y) :=
        continuous_const_smul (D.q a).2
      exact continuous_const.prodMk hScale
    have hψ := (hReg n).2.1.continuousAt.comp (f := radialMap D.q a) hMap.continuousAt
    have hReadA : ContinuousAt (seedFluxKomarReadA D v) n.val := by
      unfold seedFluxKomarReadA
      exact (((continuousAt_const.mul hL).sub (continuousAt_const.mul hw)).add
        (continuousAt_const.mul hψ)).add (continuousAt_const.mul (hmDiv n))
    have hReadB : ContinuousAt (seedFluxKomarReadB D v Y) n.val := by
      unfold seedFluxKomarReadB
      exact ((continuousAt_const.mul hL).sub (continuousAt_const.mul hψ)).add
        ((continuousAt_const.mul (hQ n).continuousAt).div_const r)
    exact ((hα n).continuousAt.mul hReadA).add ((hXcut n).fst.snd.continuousAt.mul hReadB)
  have hPoint (n : Angle) :
      seedFluxKomarRim D v X n.val =
        readPair n.val - seedFluxKomarCorrection m α n.val + seedFluxKomarCorrection Z Q n.val := by
    have hSum : (r^2 / D.k a) * (∑ i : Axis,
        (flatRicciCutDerivative (seedSphereShift D v.1 i) (a,n.val) - 2*m i n.val/r) * Z i n.val) =
        ∑ i : Axis, Z i n.val * flatFaceSpherePartial Q i n.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, (hShift n).2 i, mul_comm]
    have hRadial : β n.val * (2 * Q n.val / r) =
        -(flatFaceSphereDiv Z n.val * Q n.val) := by
      calc
        β n.val * (2 * Q n.val / r) = (2 * β n.val) * Q n.val / r := by ring
        _ = -(flatFaceSphereDiv Z n.val * Q n.val) := by
          rw [hβ n, div_eq_iff hr.ne']
          ring
    simp only [seedFluxKomarRim, readPair, seedFluxKomarReadA, seedFluxKomarReadB,
      seedFluxKomarCorrection]
    change α n.val * (_ + flatFaceSphereDiv m n.val) + β n.val * _ -
      (∑ i : Axis, m i n.val * flatFaceSpherePartial α i n.val) +
      ((r^2 / D.k a) * (∑ i : Axis,
        (flatRicciCutDerivative (seedSphereShift D v.1 i) (a,n.val) - 2*m i n.val/r) * Z i n.val)) =
      α n.val * (_ + 2 * flatFaceSphereDiv m n.val) + β n.val * (_ + 2 * Q n.val / r) -
        (flatFaceSphereDiv m n.val * α n.val +
          ∑ i : Axis, m i n.val * flatFaceSpherePartial α i n.val) +
        (flatFaceSphereDiv Z n.val * Q n.val + ∑ i : Axis, Z i n.val * flatFaceSpherePartial Q i n.val)
    rw [hSum, mul_add (β n.val), hRadial]
    ring
  change _ = ∫ n : Angle, readPair n.val ∂solid
  rw [integral_congr_ae (.of_forall hPoint)]
  calc
    _ = (∫ n : Angle, readPair n.val - seedFluxKomarCorrection m α n.val ∂solid) +
        (∫ n : Angle, seedFluxKomarCorrection Z Q n.val ∂solid) :=
      integral_add (hRead.sub hmInt) hZInt
    _ = _ := by rw [integral_sub hRead hmInt, hmZero, hZZero, sub_zero, add_zero]

end QG.Scalar.Laboratory
