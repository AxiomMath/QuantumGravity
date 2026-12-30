import QG.Scalar.Measurements.Stations.Waves.StationWaveInterior
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! Conservation of the radial Wronskian from a spacelike cut to the null face. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private shift shift_field shift_time from QG.Scalar.Measurements.Stations.Waves.StationWaveInterior
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall
open private stationWaveTime_zero stationWaveTime_angular_regular
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMaster_graphFlux_mono from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

private theorem wronskian_faceDeriv (R x : ℝ) {A : ℝ × ℝ → ℝ}
    (hA : DifferentiableAt ℝ A (R-x,x)) :
    deriv (fun y => A (R-y,y)) x =
      radialSliceDeriv A (R-x,x) - angularSliceDeriv A (R-x,x) := by
  have hLine : HasDerivAt (fun y : ℝ => (R-y,y)) ((-1:ℝ),(1:ℝ)) x :=
    ((hasDerivAt_id' x).const_sub R).prodMk (hasDerivAt_id' x)
  have hRead := (hA.hasFDerivAt.comp_hasDerivAt_of_eq x hLine rfl).deriv
  rw [show ((-1,1) : ℝ × ℝ) = (0,1) - (1,0) by ext <;> norm_num,
    map_sub, ← radialSliceDeriv_eq hA, ← angularSliceDeriv_eq hA] at hRead
  exact hRead

/-- Two regular solutions with the same potential have equal spacelike and
characteristic Wronskians on the triangle above any spacelike cut. -/
theorem stationWaveWronskian {b t s : ℝ} (hs : s ∈ Ico t b)
    {u v : ℝ × ℝ → ℝ} {m : ModeIndex} {Y Z : ℝ × ℝ → ℝ}
    {d e : ℕ} {f g : ℕ → ℝ → ℝ}
    (hY : StationWaveField b t d (stationWavePotential id u v m) Y f)
    (hZ : StationWaveField b t e (stationWavePotential id u v m) Z g) :
    (∫ x in (0:ℝ)..(b-s), Z (s,x) * stationWaveTime Y 1 (s,x) -
      stationWaveTime Z 1 (s,x) * Y (s,x)) =
      ∫ x in (0:ℝ)..(b-s), f 0 x * deriv (g 0) x - deriv (f 0) x * g 0 x := by
  let R := b-s
  let T := seedMasterGraphTriangle 1 R
  let Y₀ := Y ∘ shift s
  let Z₀ := Z ∘ shift s
  let W := stationWavePotential id (u ∘ shift s) (v ∘ shift s) m
  let E (p : ℝ × ℝ) := Z₀ p * angularSliceDeriv Y₀ p - angularSliceDeriv Z₀ p * Y₀ p
  let F (p : ℝ × ℝ) := Y₀ p * radialSliceDeriv Z₀ p - radialSliceDeriv Y₀ p * Z₀ p
  have hR : 0 < R := sub_pos.mpr hs.2
  have hY₀ : StationWaveField R 0 d W Y₀ f := shift_field hY hs.1
  have hZ₀ : StationWaveField R 0 e W Z₀ g := shift_field hZ hs.1
  have hOff {k : ℕ} {A : ℝ × ℝ → ℝ} {a : ℕ → ℝ → ℝ}
      (hA : StationWaveField R 0 k W A a) {p : ℝ × ℝ} (hp : p ∈ T) (hx : 0 < p.2) :
      ContDiffAt ℝ 2 A p := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    exact (hA.regular p ht htx hx).of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hC1 {k : ℕ} {A : ℝ × ℝ → ℝ} {a : ℕ → ℝ → ℝ}
      (hA : StationWaveField R 0 k W A a) (p : ℝ × ℝ) (hp : p ∈ T) :
      ContDiffAt ℝ 1 A p := by
    rcases hp.1.1.eq_or_lt with hx | hx
    · obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
      have hPoint : p = (p.1,0) := Prod.ext rfl hx.symm
      rw [hPoint]
      simpa only [stationWaveTime_zero] using
        (hA.axis p.1 ⟨ht, by linarith only [htx, hx]⟩ 0 (Nat.zero_le _)).1
    · exact (hOff hA hp hx).of_le (by norm_num)
  have hContinuous {k : ℕ} {A : ℝ × ℝ → ℝ} {a : ℕ → ℝ → ℝ}
      (hA : StationWaveField R 0 k W A a) :
      ContinuousOn A T ∧ ContinuousOn (angularSliceDeriv A) T ∧
        ContinuousOn (radialSliceDeriv A) T := by
    refine ⟨fun p hp => (hC1 hA p hp).continuousAt.continuousWithinAt, ?_, ?_⟩
    · intro p hp
      exact (stationWaveTime_angular_regular 0 (hC1 hA p hp)).continuousAt.continuousWithinAt
    · intro p hp
      exact (radialSliceDeriv_contDiffAt (m := 0) (hC1 hA p hp)).continuousAt.continuousWithinAt
  obtain ⟨hYc, hYt, hYx⟩ := hContinuous hY₀
  obtain ⟨hZc, hZt, hZx⟩ := hContinuous hZ₀
  have hEc : ContinuousOn E T := (hZc.mul hYt).sub (hZt.mul hYc)
  have hFc : ContinuousOn F T := (hYc.mul hZx).sub (hYx.mul hZc)
  have hFAxis (r : ℝ) (hr : r ∈ Icc 0 R) : F (r,0) = 0 := by
    have hY0 : Y₀ (r,0) = 0 := by
      simpa only [stationWaveTime_zero] using (hY₀.axis r hr 0 (Nat.zero_le _)).2
    have hZ0 : Z₀ (r,0) = 0 := by
      simpa only [stationWaveTime_zero] using (hZ₀.axis r hr 0 (Nat.zero_le _)).2
    simp only [F, hY0, hZ0, zero_mul, mul_zero, sub_self]
  have hCurrents (p : ℝ × ℝ) (hp : p ∈ T) (hx : 0 < p.2) :
      (ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p) ∧
        angularSliceDeriv E p + radialSliceDeriv F p = 0 := by
    have hy := hOff hY₀ hp hx
    have hz := hOff hZ₀ hp hx
    have hy₁ : ContDiffAt ℝ 1 Y₀ p := hy.of_le (by norm_num)
    have hz₁ : ContDiffAt ℝ 1 Z₀ p := hz.of_le (by norm_num)
    have hyt := stationWaveTime_angular_regular 1 hy
    have hzt := stationWaveTime_angular_regular 1 hz
    have hyx := radialSliceDeriv_contDiffAt (m := 1) hy
    have hzx := radialSliceDeriv_contDiffAt (m := 1) hz
    refine ⟨⟨(hz₁.mul hyt).sub (hzt.mul hy₁), (hy₁.mul hzx).sub (hyx.mul hz₁)⟩, ?_⟩
    have hEu := (((seedUpper_sliceU hz₁.differentiableAt_one).fun_mul
      (seedUpper_sliceU hyt.differentiableAt_one)).fun_sub
      ((seedUpper_sliceU hzt.differentiableAt_one).fun_mul
        (seedUpper_sliceU hy₁.differentiableAt_one))).deriv
    have hFr := (((seedUpper_sliceR hy₁.differentiableAt_one).fun_mul
      (seedUpper_sliceR hzx.differentiableAt_one)).fun_sub
      ((seedUpper_sliceR hyx.differentiableAt_one).fun_mul
        (seedUpper_sliceR hz₁.differentiableAt_one))).deriv
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    have hyEq : stationWaveResidual W Y₀ p = 0 := by
      simpa only [stationWaveTime_zero] using hY₀.equation p ht htx hx 0 (Nat.zero_le _)
    have hzEq : stationWaveResidual W Z₀ p = 0 := by
      simpa only [stationWaveTime_zero] using hZ₀.equation p ht htx hx 0 (Nat.zero_le _)
    calc
      _ = Z₀ p * stationWaveResidual W Y₀ p - stationWaveResidual W Z₀ p * Y₀ p := by
        change angularSliceDeriv E p = _ at hEu
        change radialSliceDeriv F p = _ at hFr
        rw [hEu, hFr, stationWaveResidual, stationWaveResidual]
        ring
      _ = 0 := by rw [hyEq, hzEq, mul_zero, zero_mul, sub_self]
  have hFlux : (∫ x in (0:ℝ)..R, E (0,x)) = ∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x) := by
    apply le_antisymm
    · simpa only [one_mul] using seedMaster_graphFlux_mono (s := 1) zero_lt_one hR E F E F hEc hFc
        (fun r hr => hFAxis r (by simpa only [one_mul] using hr))
        (fun _ _ _ => ⟨rfl,rfl⟩) (fun p hp hx => (hCurrents p hp hx).1)
        (fun p hp hx => le_of_eq (hCurrents p hp hx).2.symm)
    · have hNeg := seedMaster_graphFlux_mono (s := 1) zero_lt_one hR (-E) (-F) (-E) (-F)
        hEc.neg hFc.neg
        (fun r hr => by simp only [Pi.neg_apply, hFAxis r (by simpa only [one_mul] using hr), neg_zero])
        (fun _ _ _ => ⟨rfl,rfl⟩)
        (fun p hp hx => ⟨(hCurrents p hp hx).1.1.neg, (hCurrents p hp hx).1.2.neg⟩)
        (fun p hp hx => by
          have h := (hCurrents p hp hx).2
          simp only [angularSliceDeriv, radialSliceDeriv, Pi.neg_apply, deriv.fun_neg, ← neg_add]
          change 0 ≤ -(angularSliceDeriv E p + radialSliceDeriv F p)
          rw [h, neg_zero])
      simpa only [one_mul, Pi.neg_apply, ← neg_add, intervalIntegral.integral_neg, neg_le_neg_iff]
        using hNeg
  have hTrace {k : ℕ} {A : ℝ × ℝ → ℝ} {a : ℕ → ℝ → ℝ}
      (hA : StationWaveField b t k (stationWavePotential id u v m) A a)
      (x : ℝ) (hx : x ∈ Ioo 0 R) :
      (fun y => (A ∘ shift s) (R-y,y)) =ᶠ[𝓝 x] a 0 := by
    have hUpper : x < b-t := by linarith only [hx.2, hs.1, show R = b-s from rfl]
    filter_upwards [Ioo_mem_nhds hx.1 hUpper] with y hy
    change A (R-y+s,y) = a 0 y
    rw [show R-y+s = b-y by dsimp only [R]; ring]
    simpa only [stationWaveTime_zero] using hA.trace y ⟨hy.1,hy.2.le⟩ 0 (Nat.zero_le _)
  calc
    _ = ∫ x in (0:ℝ)..R, E (0,x) := by
      have hTime (A : ℝ × ℝ → ℝ) : angularSliceDeriv A = stationWaveTime A 1 := by
        funext p
        simp only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv]
      simp only [R, E, Y₀, Z₀, hTime, shift_time, Function.comp_apply, shift, zero_add]
    _ = ∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x) := hFlux
    _ = _ := by
      rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2.le),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hp : (R-x,x) ∈ T := ⟨⟨hx.1.le,hx.2.le⟩, sub_nonneg.mpr hx.2.le, (one_mul _).symm.le⟩
      have hy := hTrace hY x hx
      have hz := hTrace hZ x hx
      have hyDer := (wronskian_faceDeriv R x ((hOff hY₀ hp hx.1).differentiableAt two_ne_zero)).symm.trans
        hy.deriv_eq
      have hzDer := (wronskian_faceDeriv R x ((hOff hZ₀ hp hx.1).differentiableAt two_ne_zero)).symm.trans
        hz.deriv_eq
      change E (R-x,x) + F (R-x,x) = _
      calc
        _ = Y₀ (R-x,x) *
              (radialSliceDeriv Z₀ (R-x,x) - angularSliceDeriv Z₀ (R-x,x)) -
            (radialSliceDeriv Y₀ (R-x,x) - angularSliceDeriv Y₀ (R-x,x)) * Z₀ (R-x,x) := by
          dsimp only [E, F]
          ring
        _ = _ := by rw [hyDer, hzDer, show Y₀ (R-x,x) = f 0 x from hy.eq_of_nhds,
          show Z₀ (R-x,x) = g 0 x from hz.eq_of_nhds]

end QG.Scalar.Measurements.Stations
