import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedField
import QG.Scalar.Measurements.Stations.Waves.StationWaveWronskian
import QG.Scalar.Measurements.Stations.Waves.StationWaveFuture

/-! The Wronskian of two advanced solutions as a signed spacetime pairing. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Topology Interval

namespace QG.Scalar.Measurements.Stations

open private advanced_signedFuture from QG.Scalar.Measurements.Stations.Waves.StationWaveFuture
open private shift shift_smooth shift_wave shift_time
  from QG.Scalar.Measurements.Stations.Waves.StationWaveInterior
open private stationWaveBall_mem stationWaveBall_face from QG.Scalar.Measurements.Stations.Waves.StationWaveBall
open private stationWaveTime_angular_regular from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMaster_graphFlux_mono from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
open private wronskian_faceDeriv from QG.Scalar.Measurements.Stations.Waves.StationWaveWronskian

set_option autoImplicit false

/-- The radial Wronskian on the initial cut, in the order of the complex
pairing of the advanced solution with its forcing. -/
noncomputable def stationWaveAdvancedForm (a b : ℝ) (Y Z : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..(b-a), Z (a,x) * stationWaveTime Y 1 (a,x) -
    stationWaveTime Z 1 (a,x) * Y (a,x)

private theorem advanced_shift {a b : ℝ} {V Y f : ℝ × ℝ → ℝ}
    (hY : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Y p ∧ stationWaveResidual V Y p = f p)
    (hA : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0) :
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b-a → 0 < p.2 →
      ContDiffAt ℝ 2 (Y ∘ shift a) p ∧
        stationWaveResidual (V ∘ shift a) (Y ∘ shift a) p = (f ∘ shift a) p) ∧
    (∀ t ∈ Icc 0 (b-a), ContDiffAt ℝ 1 (Y ∘ shift a) (t,0) ∧ (Y ∘ shift a) (t,0) = 0) := by
  constructor
  · intro p ht htx hx
    have h := hY (shift a p) (le_add_of_nonneg_left ht)
      (by dsimp only [shift]; linarith) hx
    refine ⟨h.1.comp p (shift_smooth a).contDiffAt, ?_⟩
    rw [shift_wave]
    exact h.2
  · intro t ht
    have h := hA (t+a) ⟨le_add_of_nonneg_left ht.1, le_sub_iff_add_le.mp ht.2⟩
    exact ⟨h.1.comp (t,0) (shift_smooth a).contDiffAt, h.2⟩

/-- Zero null trace of the first field suffices for its mixed Wronskian
with a regular second field to equal the signed pairing on the forcing strip. -/
theorem stationWaveMixedFlux_closed {a l b : ℝ} (ha : a < l) (hl : l < b)
    {V Y Z f g : ℝ × ℝ → ℝ} (hY : StationWaveAdvancedField a b V Y f)
    (hZ : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Z p ∧ stationWaveResidual V Z p = g p)
    (hA : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 Z (s,0) ∧ Z (s,0) = 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hS : ∀ p ∈ tsupport f ∪ tsupport g, a < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1+p.2 ≤ b) :
    stationWaveAdvancedForm a b Y Z =
      ∫ s in a..l, ∫ x in (0:ℝ)..(b-a), Y (s,x) * g (s,x) - Z (s,x) * f (s,x) := by
  let R := b-a
  let T := seedMasterGraphTriangle 1 R
  let Y₀ := Y ∘ shift a
  let Z₀ := Z ∘ shift a
  let V₀ := V ∘ shift a
  let Q (p : ℝ × ℝ) := Y p * g p - Z p * f p
  let P (p : ℝ × ℝ) := ∫ t in p.1..R, (Q ∘ shift a) (t,p.2)
  let E (p : ℝ × ℝ) := Z₀ p * angularSliceDeriv Y₀ p - angularSliceDeriv Z₀ p * Y₀ p
  let F (p : ℝ × ℝ) := Y₀ p * radialSliceDeriv Z₀ p - radialSliceDeriv Y₀ p * Z₀ p
  let E' (p : ℝ × ℝ) := E p - P p
  have hR : 0 < R := sub_pos.mpr (ha.trans hl)
  have hQOff (p : ℝ × ℝ) (hp : p ∉ tsupport f ∪ tsupport g) : Q p = 0 := by
    have hpF : p ∉ tsupport f := fun h => hp (Or.inl h)
    have hpG : p ∉ tsupport g := fun h => hp (Or.inr h)
    simp only [Q, image_eq_zero_of_notMem_tsupport hpF, image_eq_zero_of_notMem_tsupport hpG,
      mul_zero, sub_self]
  have hQ : ContDiff ℝ 1 Q := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport f ∪ tsupport g
    · obtain ⟨ht, _, hx, htx⟩ := hS p hp
      have hy : ContDiffAt ℝ 1 Y p := (hY.equation p ht.le htx hx).1.of_le (by norm_num)
      have hz : ContDiffAt ℝ 1 Z p := (hZ p ht.le htx hx).1.of_le (by norm_num)
      exact (hy.mul hg.contDiffAt).sub (hz.mul hf.contDiffAt)
    · have hNear : (tsupport f ∪ tsupport g)ᶜ ∈ 𝓝 p :=
        ((isClosed_tsupport f).union (isClosed_tsupport g)).isOpen_compl.mem_nhds hp
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hNear] with q hq
      exact hQOff q hq
  obtain ⟨hP, hPt, hPI⟩ := advanced_signedFuture hR (hQ.comp (shift_smooth a))
  obtain ⟨hYE, hYA⟩ := advanced_shift hY.equation hY.axis
  obtain ⟨hZE, hZA⟩ := advanced_shift hZ hA
  have hOff {A q : ℝ × ℝ → ℝ}
      (hEq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
        ContDiffAt ℝ 2 A p ∧ stationWaveResidual V₀ A p = q p)
      {p : ℝ × ℝ} (hp : p ∈ T) (hx : 0 < p.2) :=
    hEq p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hx
  have hC1 {A : ℝ × ℝ → ℝ} (hReg : ∀ p ∈ T, 0 < p.2 → ContDiffAt ℝ 2 A p)
      (hAxis : ∀ t ∈ Icc 0 R, ContDiffAt ℝ 1 A (t,0) ∧ A (t,0) = 0)
      (p : ℝ × ℝ) (hp : p ∈ T) : ContDiffAt ℝ 1 A p := by
    rcases hp.1.1.eq_or_lt with hx | hx
    · obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
      rw [show p = (p.1,0) from Prod.ext rfl hx.symm]
      exact (hAxis p.1 ⟨ht, by linarith only [htx, hx]⟩).1
    · exact (hReg p hp hx).of_le (by norm_num)
  have hYReg := hC1 (fun _ hp hx => (hOff hYE hp hx).1) hYA
  have hZReg := hC1 (fun _ hp hx => (hOff hZE hp hx).1) hZA
  have hContinuous {A : ℝ × ℝ → ℝ} (hReg : ∀ p ∈ T, ContDiffAt ℝ 1 A p) :
      ContinuousOn A T ∧ ContinuousOn (angularSliceDeriv A) T ∧
        ContinuousOn (radialSliceDeriv A) T := by
    refine ⟨fun p hp => (hReg p hp).continuousAt.continuousWithinAt, ?_, ?_⟩
    · intro p hp
      exact (stationWaveTime_angular_regular 0 (hReg p hp)).continuousAt.continuousWithinAt
    · intro p hp
      exact (radialSliceDeriv_contDiffAt (m := 0) (hReg p hp)).continuousAt.continuousWithinAt
  obtain ⟨hYc, hYt, hYx⟩ := hContinuous hYReg
  obtain ⟨hZc, hZt, hZx⟩ := hContinuous hZReg
  have hEc : ContinuousOn E T := (hZc.mul hYt).sub (hZt.mul hYc)
  have hE'c : ContinuousOn E' T := hEc.sub hP.continuous.continuousOn
  have hFc : ContinuousOn F T := (hYc.mul hZx).sub (hYx.mul hZc)
  have hFAxis (r : ℝ) (hr : r ∈ Icc 0 R) : F (r,0) = 0 := by
    have hy : Y₀ (r,0) = 0 := (hYA r hr).2
    have hz : Z₀ (r,0) = 0 := (hZA r hr).2
    simp only [F, hy, hz, zero_mul, mul_zero, sub_self]
  have hCurrents (p : ℝ × ℝ) (hp : p ∈ T) (hx : 0 < p.2) :
      (ContDiffAt ℝ 1 E' p ∧ ContDiffAt ℝ 1 F p) ∧
        angularSliceDeriv E' p + radialSliceDeriv F p = 0 := by
    obtain ⟨hy, hyEq⟩ := hOff hYE hp hx
    obtain ⟨hz, hzEq⟩ := hOff hZE hp hx
    have hy₁ : ContDiffAt ℝ 1 Y₀ p := hy.of_le (by norm_num)
    have hz₁ : ContDiffAt ℝ 1 Z₀ p := hz.of_le (by norm_num)
    have hyt := stationWaveTime_angular_regular 1 hy
    have hzt := stationWaveTime_angular_regular 1 hz
    have hyx := radialSliceDeriv_contDiffAt (m := 1) hy
    have hzx := radialSliceDeriv_contDiffAt (m := 1) hz
    have hE : ContDiffAt ℝ 1 E p := (hz₁.mul hyt).sub (hzt.mul hy₁)
    refine ⟨⟨hE.sub hP.contDiffAt, (hy₁.mul hzx).sub (hyx.mul hz₁)⟩, ?_⟩
    have hEu := (((seedUpper_sliceU hz₁.differentiableAt_one).fun_mul
      (seedUpper_sliceU hyt.differentiableAt_one)).fun_sub
      ((seedUpper_sliceU hzt.differentiableAt_one).fun_mul
        (seedUpper_sliceU hy₁.differentiableAt_one))).deriv
    have hFr := (((seedUpper_sliceR hy₁.differentiableAt_one).fun_mul
      (seedUpper_sliceR hzx.differentiableAt_one)).fun_sub
      ((seedUpper_sliceR hyx.differentiableAt_one).fun_mul
        (seedUpper_sliceR hz₁.differentiableAt_one))).deriv
    have hE'u : angularSliceDeriv E' p = angularSliceDeriv E p - angularSliceDeriv P p :=
      ((seedUpper_sliceU hE.differentiableAt_one).fun_sub
        (seedUpper_sliceU hP.contDiffAt.differentiableAt_one)).deriv
    calc
      _ = Z₀ p * stationWaveResidual V₀ Y₀ p - stationWaveResidual V₀ Z₀ p * Y₀ p -
          angularSliceDeriv P p := by
        change angularSliceDeriv E p = _ at hEu
        change radialSliceDeriv F p = _ at hFr
        rw [hE'u, hEu, hFr, stationWaveResidual, stationWaveResidual]
        ring
      _ = 0 := by
        rw [hyEq, hzEq, hPt p]
        dsimp only [Q, Y₀, Z₀, Function.comp_apply]
        ring
  have hFlux : (∫ x in (0:ℝ)..R, E' (0,x)) = ∫ x in (0:ℝ)..R, E' (R-x,x) + F (R-x,x) := by
    apply le_antisymm
    · simpa only [one_mul] using seedMaster_graphFlux_mono (s := 1) zero_lt_one hR E' F E' F hE'c hFc
        (fun r hr => hFAxis r (by simpa only [one_mul] using hr))
        (fun _ _ _ => ⟨rfl,rfl⟩) (fun p hp hx => (hCurrents p hp hx).1)
        (fun p hp hx => le_of_eq (hCurrents p hp hx).2.symm)
    · have hNeg := seedMaster_graphFlux_mono (s := 1) zero_lt_one hR (-E') (-F) (-E') (-F)
        hE'c.neg hFc.neg
        (fun r hr => by simp only [Pi.neg_apply, hFAxis r (by simpa only [one_mul] using hr), neg_zero])
        (fun _ _ _ => ⟨rfl,rfl⟩)
        (fun p hp hx => ⟨(hCurrents p hp hx).1.1.neg, (hCurrents p hp hx).1.2.neg⟩)
        (fun p hp hx => by
          simp only [angularSliceDeriv, radialSliceDeriv, Pi.neg_apply, deriv.fun_neg, ← neg_add]
          change 0 ≤ -(angularSliceDeriv E' p + radialSliceDeriv F p)
          rw [(hCurrents p hp hx).2, neg_zero])
      simpa only [one_mul, Pi.neg_apply, ← neg_add, intervalIntegral.integral_neg, neg_le_neg_iff]
        using hNeg
  have hRim (x : ℝ) (hx : x ∈ Ioc 0 R) : P (R-x,x) = 0 := by
    change (∫ t in (R-x)..R, (Q ∘ shift a) (t,x)) = 0
    trans ∫ t in (R-x)..R, (0:ℝ)
    · apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le (sub_le_self R hx.1.le)] at ht
      apply hQOff
      intro h
      have htx := (hS _ h).2.2.2
      change t+a+x ≤ b at htx
      linarith only [ht.1, htx, show R = b-a from rfl]
    · exact intervalIntegral.integral_zero
  have hProof : (∫ x in (0:ℝ)..R, E' (0,x)) = 0 := by
    rw [hFlux]
    trans ∫ x in (0:ℝ)..R, (0:ℝ)
    · apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hR.le] at hx
      have hAtFace (y : ℝ) (hy : y ∈ Ioc 0 R) : Y₀ (R-y,y) = 0 := by
        change Y (R-y+a,y) = 0
        rw [show R-y+a = b-y by dsimp only [R]; ring]
        exact hY.trace y hy
      have hy := (hYReg _ (stationWaveBall_face hx)).differentiableAt_one
      have hline : DifferentiableAt ℝ (fun y : ℝ => (R-y,y)) x :=
        ((differentiableAt_const _).sub differentiableAt_id).prodMk differentiableAt_id
      have hdiff : DifferentiableAt ℝ (fun y => Y₀ (R-y,y)) x :=
        hy.comp (f := fun y : ℝ => (R-y,y)) x hline
      have hzero : HasDerivWithinAt (fun y => Y₀ (R-y,y)) 0 (Ioc 0 R) x :=
        (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem hAtFace hx
      have hUnique := uniqueDiffOn_Ioc (0:ℝ) R x hx
      have hDeriv : deriv (fun y => Y₀ (R-y,y)) x = 0 :=
        (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hUnique).symm.trans (hzero.derivWithin hUnique)
      have hTangent : radialSliceDeriv Y₀ (R-x,x) = angularSliceDeriv Y₀ (R-x,x) :=
        sub_eq_zero.mp ((wronskian_faceDeriv R x hy).symm.trans hDeriv)
      simp only [E', E, F, hAtFace x hx, hTangent, hRim x hx, zero_mul, mul_zero, sub_zero, zero_sub]
      ring
    · exact intervalIntegral.integral_zero
  have hEcut : IntervalIntegrable (fun x => E (0,x)) volume 0 R :=
    (hEc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hx, le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hx.2)⟩))
        |>.intervalIntegrable_of_Icc hR.le
  have hPcut : IntervalIntegrable (fun x => P (0,x)) volume 0 R :=
    (hP.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  change (∫ x in (0:ℝ)..R, E (0,x) - P (0,x)) = 0 at hProof
  rw [intervalIntegral.integral_sub hEcut hPcut] at hProof
  let J (t : ℝ) := ∫ x in (0:ℝ)..R, Q (t,x)
  have hJ : Continuous J := by
    simp only [J, intervalIntegral.integral_of_le hR.le, ← integral_Icc_eq_integral_Ioc]
    refine continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun t x => Q (t,x)) ?_ isCompact_Icc
    change Continuous Q
    exact hQ.continuous
  calc
    _ = ∫ x in (0:ℝ)..R, E (0,x) := by
      have hTime (A : ℝ × ℝ → ℝ) : angularSliceDeriv A = stationWaveTime A 1 := by
        funext p
        simp only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv]
      simp only [stationWaveAdvancedForm, R, E, Y₀, Z₀, hTime, shift_time,
        Function.comp_apply, shift, zero_add]
    _ = ∫ t in (0:ℝ)..R, J (t+a) := by
      change (∫ x in (0:ℝ)..R, P (0,x)) = ∫ t in (0:ℝ)..R, J (t+a) at hPI
      exact (sub_eq_zero.mp hProof).trans hPI
    _ = ∫ t in a..b, J t := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, show R+a = b by dsimp only [R]; ring]
    _ = _ := by
      have hTail : (∫ t in l..b, J t) = 0 := by
        trans ∫ t in l..b, (0:ℝ)
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hl.le] at ht
          have hq (x : ℝ) : Q (t,x) = 0 :=
            hQOff _ (fun h => not_lt_of_ge ht.1 (hS _ h).2.1)
          simp only [J, hq, intervalIntegral.integral_zero]
        · exact intervalIntegral.integral_zero
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hJ.intervalIntegrable a l) (hJ.intervalIntegrable l b), hTail, add_zero]

/-- The mixed flux identity for sources supported strictly below the null face. -/
theorem stationWaveMixedFlux {a l b : ℝ} (ha : a < l) (hl : l < b)
    {V Y Z f g : ℝ × ℝ → ℝ} (hY : StationWaveAdvancedField a b V Y f)
    (hZ : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Z p ∧ stationWaveResidual V Z p = g p)
    (hA : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 Z (s,0) ∧ Z (s,0) = 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hS : ∀ p ∈ tsupport f ∪ tsupport g, a < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1+p.2 < b) :
    stationWaveAdvancedForm a b Y Z =
      ∫ s in a..l, ∫ x in (0:ℝ)..(b-a), Y (s,x) * g (s,x) - Z (s,x) * f (s,x) :=
  stationWaveMixedFlux_closed ha hl hY hZ hA hf hg fun p hp =>
    let ⟨ht, hl', hx, hb⟩ := hS p hp
    ⟨ht, hl', hx, hb.le⟩

/-- The mixed flux identity specialized to two advanced solutions. -/
theorem stationWaveAdvancedFlux {a l b : ℝ} (ha : a < l) (hl : l < b)
    {V Y Z f g : ℝ × ℝ → ℝ} (hY : StationWaveAdvancedField a b V Y f)
    (hZ : StationWaveAdvancedField a b V Z g) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hS : ∀ p ∈ tsupport f ∪ tsupport g, a < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1+p.2 < b) :
    stationWaveAdvancedForm a b Y Z =
      ∫ s in a..l, ∫ x in (0:ℝ)..(b-a), Y (s,x) * g (s,x) - Z (s,x) * f (s,x) :=
  stationWaveMixedFlux ha hl hY hZ.equation hZ.axis hf hg hS

end QG.Scalar.Measurements.Stations
