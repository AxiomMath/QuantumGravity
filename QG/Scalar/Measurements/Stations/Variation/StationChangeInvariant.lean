import QG.Scalar.Measurements.Stations.Variation.StationChangeGauge
import QG.Scalar.Measurements.Stations.Variation.StationChangeOneForm

/-! Cancellation of the angular displacement in the full odd radial read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular movePoints)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private oddEnergy_integrand oddEnergy_weight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private seedFluxOdd_mix seedFluxOdd_angle SeedDiamondRawInputs.signedGreen_oddMix_move
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The original mixed read minus the derivative of the original shear
is the corresponding Bondi expression on every quotient tangent. -/
theorem stationChange_invariant {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (m : ModeIndex), m.type = .odd →
        let v := movePoints D.g D.field (A-R) V.ξ
        let B := fun q => seedProjectedOddShear D H m (A-R).1 q / q.2^2
        let X := fun q => seedProjectedOddShear D H m v.1 q / q.2^2
        let U := seedMasterReadOddShift D H m v.1
        ∀ a ∈ D.patch, DifferentiableAt ℝ B a ∧ ∀ w : QuotientPoint,
          stationProbeMixed D H m (A-R).1 w a - fderiv ℝ B a w =
            -(w.1 * U a) - fderiv ℝ X a w := by
  intro D J R A hR hA V H m hm v B X U a ha
  let Z := P.polarLieCoordinate V.ξ
  let W := seedFluxOdd_angle H m Z
  let k := stationProbeMixed D H m (A-R).1
  have hZ := P.polarLieCoordinate_smooth_cut hχ hz ha 1
    (fun n => V.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1)
  have hW : ContDiffAt ℝ 1 W a :=
    seedTrace_integral_smoothAt (E := oddEnergy_integrand H m (fun q i => (Z q).2 i)) 1
      (fun n => ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a,n.val) (hZ n).snd).mul
          ((oddEnergy_weight_smooth H hm n i).comp (a,n.val) contDiffAt_snd))
  have hX : ContDiffAt ℝ 2 X a :=
    (P.signedGreen_seedMasterRegular hχ hz hR hA V.gauge ha H m).2.2.2.2.2.1
  have hGauge : B =ᶠ[𝓝 a] fun q => X q - W q / angular m := by
    filter_upwards [D.chart.1.eventually_mem ha] with q hq
    have h : X q = B q + W q / angular m := stationChange_gauge P hχ hz hR hA V H m hm q hq
    rw [h, add_sub_cancel_right]
  have hDX := hX.differentiableAt (by norm_num)
  have hDW := hW.differentiableAt_one
  simp only [div_eq_mul_inv] at hGauge
  refine ⟨(hDX.sub (hDW.mul_const _)).congr_of_eventuallyEq hGauge,?_⟩
  intro w
  have hB : fderiv ℝ B a w = fderiv ℝ X a w - fderiv ℝ W a w / angular m := by
    rw [hGauge.fderiv_eq,fderiv_fun_sub hDX (hDW.mul_const _),sub_apply, div_eq_mul_inv,
      fderiv_mul_const hDW,smul_apply,smul_eq_mul,mul_comm]
  have hAt (y : QuotientPoint) (hy : y = (1,0) ∨ y = (0,1)) :
      k y a = stationProbeMixed D H m v.1 y a - fderiv ℝ W a y / angular m := by
    have hMove := SeedDiamondRawInputs.signedGreen_oddMix_move P hχ hz hR hA V.gauge H m hm a ha y hy
    change seedFluxOdd_mix D H m v.1 a y = seedFluxOdd_mix D H m (A-R).1 a y +
      a.2^2 * fderiv ℝ W a y at hMove
    change seedFluxOdd_mix D H m (A-R).1 a y / (a.2^2 * angular m) =
      seedFluxOdd_mix D H m v.1 a y / (a.2^2 * angular m) - fderiv ℝ W a y / angular m
    rw [hMove, add_div, mul_div_mul_left _ _ (pow_ne_zero 2 (D.chart.2.2.2 a ha).2.1.ne'),
      add_sub_cancel_right]
  have hClock : stationProbeMixed D H m v.1 (1,0) a = -U a := by
    simp only [stationProbeMixed,U,seedMasterReadOddShift,seedSphereOddShiftRead,seedSphereShift,
      neg_mul,Finset.sum_neg_distrib,integral_neg,neg_div,neg_neg]
  have hRadial : stationProbeMixed D H m v.1 (0,1) a = 0 := by
    unfold stationProbeMixed
    rw [integral_eq_zero_of_ae,zero_div]
    exact .of_forall fun n => Finset.sum_eq_zero fun i _ => by
      rw [(V.bondi a ha _ (mem_sphere_zero_iff_norm.mp n.property)).2.1 i,zero_mul]
  have hSplit : k w a = w.1 * k (1,0) a + w.2 * k (0,1) a :=
    stationChange_oneForm P hχ hz hR hA H m a ha w
  have hDW' : fderiv ℝ W a w =
      w.1 * fderiv ℝ W a (1,0) + w.2 * fderiv ℝ W a (0,1) := by
    have hw : w = w.1 • ((1,0) : QuotientPoint) + w.2 • ((0,1) : QuotientPoint) := by
      ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change k w a - _ = _
  rw [hB,hSplit,hAt _ (.inl rfl),hAt _ (.inr rfl),hClock,hRadial,hDW']
  ring

end QG.Scalar.Measurements.Stations
