import QG.Scalar.Measurements.Stations.Rays.StationSeamCurrent
import QG.Scalar.Measurements.Stations.Rays.StationPolarCurrentRegular
import QG.Scalar.Measurements.Stations.Rays.StationPolarCurrentFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux

/-! The initial polar pairing equals the signed spacetime forcing pairing. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private advanced_signedFuture from QG.Scalar.Measurements.Stations.Waves.StationWaveFuture
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall
open private seedMaster_graphFlux_mono from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private skewDot from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

set_option maxHeartbeats 800000 in
theorem stationWardPolarFlux {ι : Type} [Fintype ι] {T b h C : ℝ}
    (ht : 0 < T) (htb : T < b) (hh : h < b)
    {A V : ℝ × ℝ → Matrix ι ι ℝ} {Y Z f g : ℝ × ℝ → ι → ℝ}
    (hA : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 1 A p ∧ ‖A p‖ ≤ C ∧ (A p)ᵀ = -A p ∧
      V p - (V p)ᵀ = (2:ℝ) • fderiv ℝ A p (-1,1))
    (hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A V Y p = f p)
    (hZ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Z p ∧ stationPolarOperator A V Z p = g p)
    (ay : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0)
    (az : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 Z (t,0) ∧ Z (t,0) = 0)
    (future : ∀ p : ℝ × ℝ, -b ≤ p.1 → h ≤ p.1+p.2 → 0 ≤ p.2 → Y p = 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : ∀ p ∈ tsupport f ∪ tsupport g, 0 < p.1 ∧ p.1 < T ∧ 0 < p.2 ∧ p.1+p.2 < b) :
    let dt := fun (w : ℝ × ℝ → ι → ℝ) (p : ℝ × ℝ) => fderiv ℝ w p (1,0)
    (∫ r in (0:ℝ)..b, Z (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
      facePolarMomentum (A (0,r)) (Z (0,r)) (dt Z (0,r)) ⬝ᵥ Y (0,r)) =
    ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b, Y (t,r) ⬝ᵥ g (t,r) - Z (t,r) ⬝ᵥ f (t,r) := by
  intro dt
  let dx (w : ℝ × ℝ → ι → ℝ) (p : ℝ × ℝ) := fderiv ℝ w p (0,1)
  let J (p : ℝ × ℝ) := facePolarCurrent (A p) (Z p) (dt Z p) (dx Z p) (Y p) (dt Y p) (dx Y p)
  let D := seedMasterGraphTriangle 1 b
  let E (p : ℝ × ℝ) := (J p).1
  let F (p : ℝ × ℝ) := (J p).2
  let Q (p : ℝ × ℝ) := Y p ⬝ᵥ g p - Z p ⬝ᵥ f p
  let P (p : ℝ × ℝ) := ∫ t in p.1..b, Q (t,p.2)
  let E' (p : ℝ × ℝ) := E p - P p
  have hb : 0 < b := ht.trans htb
  have hQOff (p : ℝ × ℝ) (hp : p ∉ tsupport f ∪ tsupport g) : Q p = 0 := by
    have hpF : p ∉ tsupport f := fun h => hp (Or.inl h)
    have hpG : p ∉ tsupport g := fun h => hp (Or.inr h)
    simp only [Q, image_eq_zero_of_notMem_tsupport hpF, image_eq_zero_of_notMem_tsupport hpG,
      dotProduct_zero, sub_self]
  have hDot {u v : ℝ × ℝ → ι → ℝ} {p : ℝ × ℝ}
      (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
      ContDiffAt ℝ 1 (fun q => u q ⬝ᵥ v q) p :=
    ContDiffAt.sum fun i _ => ((contDiffAt_pi.mp hu) i).mul ((contDiffAt_pi.mp hv) i)
  have hQ : ContDiff ℝ 1 Q := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport f ∪ tsupport g
    · obtain ⟨hs₀, _, hx, htx⟩ := hs p hp
      have hy : ContDiffAt ℝ 1 Y p := (hY p hs₀.le htx.le hx).1.of_le (by norm_num)
      have hz : ContDiffAt ℝ 1 Z p := (hZ p hs₀.le htx.le hx).1.of_le (by norm_num)
      exact (hDot hy hg.contDiffAt).sub (hDot hz hf.contDiffAt)
    · have hNear : (tsupport f ∪ tsupport g)ᶜ ∈ 𝓝 p :=
        ((isClosed_tsupport f).union (isClosed_tsupport g)).isOpen_compl.mem_nhds hp
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hNear] with q hq
      exact hQOff q hq
  obtain ⟨hP, hPt, hPI⟩ := advanced_signedFuture hb hQ
  have hCurrent : ContinuousOn J D ∧ (∀ t ∈ Icc 0 b, F (t,0) = 0) ∧
      ∀ p ∈ D, 0 < p.2 → ContDiffAt ℝ 1 J p := by
    refine stationPolarCurrentRegular (T := Z) (Y := Y) (C := C)
      (fun t ht' => ⟨(az t ht').1, (az t ht').2, (ay t ht').1, (ay t ht').2⟩) ?_
    intro p hp hx
    obtain ⟨hs₀, htx⟩ := stationWaveBall_mem hp
    have hAP := hA p hs₀ htx hx
    exact ⟨hAP.1, hAP.2.1, (hZ p hs₀ htx hx).1, (hY p hs₀ htx hx).1⟩
  have hEc : ContinuousOn E D := hCurrent.1.fst
  have hE'c : ContinuousOn E' D := hEc.sub hP.continuous.continuousOn
  have hFc : ContinuousOn F D := hCurrent.1.snd
  have hReg (p : ℝ × ℝ) (hp : p ∈ D) (hx : 0 < p.2) :
      ContDiffAt ℝ 1 E' p ∧ ContDiffAt ℝ 1 F p :=
    ⟨(hCurrent.2.2 p hp hx).fst.sub hP.contDiffAt, (hCurrent.2.2 p hp hx).snd⟩
  have hDiv (p : ℝ × ℝ) (hp : p ∈ D) (hx : 0 < p.2) :
      angularSliceDeriv E' p + radialSliceDeriv F p = 0 := by
    obtain ⟨hs₀, htx⟩ := stationWaveBall_mem hp
    obtain ⟨ha, _, hSkew, hV⟩ := hA p hs₀ htx hx
    obtain ⟨hy, hyEq⟩ := hY p hs₀ htx hx
    obtain ⟨hz, hzEq⟩ := hZ p hs₀ htx hx
    have hGreen := stationSeamCurrent (T := Z) (Y := Y) ha.differentiableAt_one hz hy hSkew hV
    change fderiv ℝ E p (1,0) + fderiv ℝ F p (0,1) =
      Z p ⬝ᵥ stationPolarOperator A V Y p - stationPolarOperator A V Z p ⬝ᵥ Y p at hGreen
    have hE := (hCurrent.2.2 p hp hx).fst
    have hF := (hCurrent.2.2 p hp hx).snd
    have hSource : angularSliceDeriv E p + radialSliceDeriv F p = -Q p := by
      rw [angularSliceDeriv_eq hE.differentiableAt_one, radialSliceDeriv_eq hF.differentiableAt_one,
        hGreen, hyEq, hzEq, dotProduct_comm (g p) (Y p)]
      dsimp only [Q]
      ring
    have hEt : angularSliceDeriv E' p = angularSliceDeriv E p - angularSliceDeriv P p :=
      ((seedUpper_sliceU hE.differentiableAt_one).fun_sub
        (seedUpper_sliceU hP.contDiffAt.differentiableAt_one)).deriv
    rw [hEt, hPt p]
    linarith only [hSource]
  have hFlux : (∫ r in (0:ℝ)..b, E' (0,r)) = ∫ r in (0:ℝ)..b, E' (b-r,r) + F (b-r,r) := by
    apply le_antisymm
    · simpa only [one_mul] using seedMaster_graphFlux_mono (s := 1) zero_lt_one hb E' F E' F
        hE'c hFc (fun t ht' => hCurrent.2.1 t (by simpa only [one_mul] using ht'))
        (fun _ _ _ => ⟨rfl,rfl⟩) hReg (fun p hp hx => le_of_eq (hDiv p hp hx).symm)
    · have hNeg := seedMaster_graphFlux_mono (s := 1) zero_lt_one hb (-E') (-F) (-E') (-F)
        hE'c.neg hFc.neg
        (fun t ht' => by
          change -F (t,0) = 0
          rw [hCurrent.2.1 t (by simpa only [one_mul] using ht'), neg_zero])
        (fun _ _ _ => ⟨rfl,rfl⟩)
        (fun p hp hx => ⟨(hReg p hp hx).1.neg, (hReg p hp hx).2.neg⟩)
        (fun p hp hx => by
          simp only [angularSliceDeriv, radialSliceDeriv, Pi.neg_apply, deriv.fun_neg, ← neg_add]
          change 0 ≤ -(angularSliceDeriv E' p + radialSliceDeriv F p)
          rw [hDiv p hp hx, neg_zero])
      simpa only [one_mul, Pi.neg_apply, ← neg_add, intervalIntegral.integral_neg, neg_le_neg_iff]
        using hNeg
  have hPFace (r : ℝ) (hr : r ∈ Ioo 0 b) : P (b-r,r) = 0 := by
    calc
      _ = ∫ t in (b-r)..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (sub_le_self b hr.1.le)]
        intro t ht'
        apply hQOff
        intro h
        have htx : t+r < b := (hs (t,r) h).2.2.2
        linarith only [ht'.1, htx]
      _ = _ := intervalIntegral.integral_zero
  have hFace (r : ℝ) (hr : r ∈ Ioo 0 b) : E (b-r,r) + F (b-r,r) = 0 := by
    let p : ℝ × ℝ := (b-r,r)
    have hOpen : IsOpen {q : ℝ × ℝ | -b < q.1 ∧ h < q.1+q.2 ∧ 0 < q.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
          (isOpen_lt continuous_const continuous_snd))
    have hp : p ∈ {q : ℝ × ℝ | -b < q.1 ∧ h < q.1+q.2 ∧ 0 < q.2} := by
      change -b < b-r ∧ h < b-r+r ∧ 0 < r
      exact ⟨(neg_lt_zero.mpr hb).trans (sub_pos.mpr hr.2),
        by simpa only [sub_add_cancel] using hh, hr.1⟩
    have hZero : Y =ᶠ[𝓝 p] (fun _ => 0) :=
      (hOpen.eventually_mem hp).mono fun q hq => future q hq.1.le hq.2.1.le hq.2.2.le
    have hDY : fderiv ℝ Y p = 0 := by rw [hZero.fderiv_eq, fderiv_const_apply]
    have hYp : Y p = 0 := hZero.eq_of_nhds
    change (J p).1 + (J p).2 = 0
    simp only [J, facePolarCurrent_futureCap, skewDot, hYp, dt, dx, hDY,
      _root_.zero_apply, sub_self, dotProduct_zero, neg_zero]
  have hProof : (∫ r in (0:ℝ)..b, E' (0,r)) = 0 := by
    rw [hFlux]
    calc
      _ = ∫ r in (0:ℝ)..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hb.le
        intro r hr
        change E (b-r,r) - P (b-r,r) + F (b-r,r) = _
        rw [hPFace r hr, sub_zero]
        exact hFace r hr
      _ = _ := intervalIntegral.integral_zero
  have hEcut : IntervalIntegrable (fun r => E (0,r)) volume 0 b :=
    (hEc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨hr, le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩))
        |>.intervalIntegrable_of_Icc hb.le
  have hPcut : IntervalIntegrable (fun r => P (0,r)) volume 0 b :=
    (hP.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  change (∫ r in (0:ℝ)..b, E (0,r) - P (0,r)) = 0 at hProof
  rw [intervalIntegral.integral_sub hEcut hPcut] at hProof
  let cost (t : ℝ) := ∫ r in (0:ℝ)..b, Q (t,r)
  have hCost : Continuous cost := by
    simp only [cost, intervalIntegral.integral_of_le hb.le, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) hQ.continuous isCompact_Icc
  have hTail : (∫ t in T..b, cost t) = 0 := by
    calc
      _ = ∫ t in T..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le htb.le]
        intro t ht'
        have hq (r : ℝ) : Q (t,r) = 0 :=
          hQOff _ (fun h => not_lt_of_ge ht'.1 (hs _ h).2.1)
        simp only [cost, hq, intervalIntegral.integral_zero]
      _ = _ := intervalIntegral.integral_zero
  calc
    _ = ∫ r in (0:ℝ)..b, E (0,r) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb.le
      intro r hr
      have hSkew := (hA (0,r) le_rfl (by simpa only [zero_add] using hr.2.le) hr.1).2.2.1
      exact (facePolarCurrent_time (A (0,r)) hSkew _ _ _ _ _ _).symm
    _ = ∫ t in (0:ℝ)..b, cost t := (sub_eq_zero.mp hProof).trans hPI
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hCost.intervalIntegrable 0 T) (hCost.intervalIntegrable T b), hTail, add_zero]

end QG.Scalar.Measurements.Stations
