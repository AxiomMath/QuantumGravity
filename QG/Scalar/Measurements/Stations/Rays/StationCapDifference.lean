import QG.Scalar.Measurements.Stations.Ward.StationWardPairing
import QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
import QG.Scalar.Measurements.Stations.Cells.StationColumnCone

/-! Differences of classical cap fields and their closed affine traces. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationWaveResidual_sub from QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
open private columnOperator_sub from QG.Scalar.Measurements.Stations.Cells.StationColumnCone
open private stationPolarMode_exists from QG.Scalar.Measurements.Stations.Ward.StationModePairs

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- Subtract two scalar solutions of the same potential on the closed cap. -/
theorem StationWaveField.capSub {b : ℝ} {V Y T : QuotientPoint → ℝ}
    (hY : StationWaveField b 0 0 V Y (fun _ r => Y (b-r,r)))
    (hT : StationWaveField b 0 0 V T (fun _ r => T (b-r,r))) :
    StationWaveField b 0 0 V (Y-T) (fun _ r => (Y-T) (b-r,r)) := by
  refine ⟨fun q ht htr hr => (hY.regular q ht htr hr).sub (hT.regular q ht htr hr), ?_, ?_, ?_⟩
  · intro q ht htr hr i hi
    have hYR : stationWaveResidual V Y q = 0 := by
      simpa only [stationWaveTime_zero] using hY.equation q ht htr hr 0 le_rfl
    have hTR : stationWaveResidual V T q = 0 := by
      simpa only [stationWaveTime_zero] using hT.equation q ht htr hr 0 le_rfl
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero]
    change stationWaveResidual V (fun p => Y p - T p) q = 0
    rw [stationWaveResidual_sub (hY.regular q ht htr hr) (hT.regular q ht htr hr), hYR, hTR, sub_zero]
  · intro s hs i hi
    obtain ⟨hy, hy0⟩ := hY.axis s hs 0 le_rfl
    obtain ⟨ht, ht0⟩ := hT.axis s hs 0 le_rfl
    simp only [stationWaveTime_zero] at hy hy0 ht ht0
    exact ⟨by simpa only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero, Pi.sub_def] using hy.sub ht,
      by simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero, Pi.sub_apply, hy0, ht0,
        sub_self]⟩
  · intro r _ i hi
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero]

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
  {C : StationRankCone D B θ u v H} {G W : Profile}

/-- Subtraction of scalar and polar fields induces subtraction of their common trace. -/
def StationCapField.diff (Y : StationCapField C W) (T : StationCapField C G) :
    StationCapField C (W-G) where
  scalar j := Y.scalar j - T.scalar j
  polar m := Y.polar m - T.polar m
  ordinary j hj := by
    obtain ⟨hY, hReadY⟩ := Y.ordinary j hj
    obtain ⟨hT, hReadT⟩ := T.ordinary j hj
    refine ⟨hY.capSub hT, ?_⟩
    intro s hs
    simp only [Pi.sub_apply, hReadY s hs, hReadT s hs]
  coupled m := by
    obtain ⟨hY, hReadY⟩ := Y.coupled m
    obtain ⟨hT, hReadT⟩ := T.coupled m
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain ⟨hy, hy0⟩ := hY.axis s hs
      obtain ⟨ht, ht0⟩ := hT.axis s hs
      exact ⟨hy.sub ht, by simp only [Pi.sub_apply, hy0, ht0, sub_self]⟩
    · intro q ht htr hr
      obtain ⟨hy, heY⟩ := hY.wave q ht htr hr
      obtain ⟨hz, heT⟩ := hT.wave q ht htr hr
      refine ⟨hy.sub hz, ?_⟩
      change stationPolarOperator _ _ (fun p => Y.polar m p - T.polar m p) q = 0
      rw [columnOperator_sub _ _ hy hz, heY, heT, sub_zero]
    · intro i s hs
      simp only [Pi.sub_apply, hReadY i s hs, hReadT i s hs]

/-- The physical cap gives a common closed trace for all scalar and polar components. -/
theorem StationCapField.trace (Y : StationCapField C W) :
    let E := C.P.realize hχ C.hz
    ∃ F : Profile, (∀ j, (∀ s ∈ Icc 0 E.B, ContDiffAt ℝ 1 (F j) s) ∧ F j 0 = 0) ∧
      (∀ j, EqOn (F j) (W j) (Ioo 0 E.B)) ∧
      (∀ j, j.type = .odd ∨ j.degree < 2 → F j E.B = Y.scalar j (0,b)) ∧
      ∀ m : StationPolarIndex, ∀ i, F (seedMasterHighPair m.1.property m.2 i) E.B = Y.polar m (0,b) i := by
  classical
  intro E
  let cap (s : ℝ) : QuotientPoint := (b-C.X s,C.X s)
  have hRange (s : ℝ) (hs : s ∈ Icc 0 E.B) : C.X s ∈ Icc 0 b := by
    simpa only [sub_zero] using C.cone.maps hs
  have hLength : 0 < E.B := C.cone.length
  have hZero : 0 ∈ Icc 0 E.B := ⟨le_rfl, hLength.le⟩
  have hb : 0 ≤ b := (hRange 0 hZero).1.trans (hRange 0 hZero).2
  have hCapDiff (s : ℝ) (hs : s ∈ Icc 0 E.B) : ContDiffAt ℝ 1 cap s :=
    ((contDiffAt_const.sub (C.cone.smooth s hs)).prodMk (C.cone.smooth s hs))
  have hCapTrace {A : QuotientPoint → ℝ}
      (hAxis : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 A (t,0) ∧ A (t,0) = 0)
      (hRegular : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 → ContDiffAt ℝ 1 A q) :
      (∀ s ∈ Icc 0 E.B, ContDiffAt ℝ 1 (fun r => A (cap r)) s) ∧ A (cap 0) = 0 := by
    refine ⟨fun s hs => ContDiffAt.comp s ?_ (hCapDiff s hs), ?_⟩
    · have hx := hRange s hs
      rcases hx.1.eq_or_lt with hx₀ | hx₀
      · simpa only [cap, ← hx₀, sub_zero] using (hAxis b ⟨hb, le_rfl⟩).1
      · exact hRegular (cap s) (sub_nonneg.mpr hx.2) (by simp [cap]) hx₀
    · simpa only [cap, C.cone.tip, sub_zero] using (hAxis b ⟨hb, le_rfl⟩).2
  have hScalar (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) :
      (∀ s ∈ Icc 0 E.B, ContDiffAt ℝ 1 (fun r => Y.scalar j (cap r)) s) ∧
        Y.scalar j (cap 0) = 0 := by
    have h := (Y.ordinary j hj).1
    refine hCapTrace (fun t ht => ?_) (fun q ht htr hr => (h.regular q ht htr hr).of_le (by norm_num))
    simpa only [stationWaveTime_zero] using h.axis t ht 0 le_rfl
  have hPolar (m : StationPolarIndex) (i : Fin 2) :
      (∀ s ∈ Icc 0 E.B, ContDiffAt ℝ 1 (fun r => Y.polar m (cap r) i) s) ∧
        Y.polar m (cap 0) i = 0 := by
    have h := (Y.coupled m).1
    refine hCapTrace (A := fun q => Y.polar m q i) (fun t ht => ?_) (fun q ht htr hr => ?_)
    · obtain ⟨hReg, hTip⟩ := h.axis t ht
      exact ⟨contDiffAt_pi.mp hReg i, congrFun hTip i⟩
    · exact contDiffAt_pi.mp ((h.wave q ht htr hr).1.of_le (by norm_num)) i
  have hExists (j : ModeIndex) :
      ∃ f : ℝ → ℝ, ((∀ s ∈ Icc 0 E.B, ContDiffAt ℝ 1 f s) ∧ f 0 = 0) ∧
        EqOn f (W j) (Ioo 0 E.B) := by
    by_cases hj : j.type = .odd ∨ j.degree < 2
    · exact ⟨fun s => Y.scalar j (cap s), hScalar j hj, (Y.ordinary j hj).2⟩
    · obtain ⟨hType, hDegree⟩ := not_or.mp hj
      let m : StationPolarIndex := ⟨⟨j.degree, Nat.le_of_not_gt hDegree⟩, j.component⟩
      obtain ⟨i, hi⟩ := stationPolarMode_exists j hType m.1.property
      have hPair : seedMasterHighPair m.1.property m.2 i = j := hi
      refine ⟨fun s => Y.polar m (cap s) i, hPolar m i, ?_⟩
      intro s hs
      have hRead := (Y.coupled m).2 i s hs
      rw [hPair] at hRead
      exact hRead
  choose F hF hEq using hExists
  have hRim {j : ModeIndex} {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f E.B)
      (hRead : EqOn f (W j) (Ioo 0 E.B)) : F j E.B = f E.B := by
    have hClosure : E.B ∈ closure (Ioo 0 E.B) := by
      rw [closure_Ioo hLength.ne]
      exact ⟨hLength.le, le_rfl⟩
    have hDiff := ((hF j).1 E.B ⟨hLength.le, le_rfl⟩).continuousAt.sub hf.continuousAt
    apply sub_eq_zero.mp
    exact hDiff.continuousWithinAt.eq_const_of_mem_closure hClosure
      (fun s hs => sub_eq_zero.mpr ((hEq j hs).trans (hRead hs).symm))
  have hX : C.X E.B = b := by simpa only [sub_zero] using C.cone.rim
  have hCapRim : cap E.B = (0,b) := by simp only [cap, hX, sub_self]
  refine ⟨F, hF, hEq, ?_, ?_⟩
  · intro j hj
    rw [hRim ((hScalar j hj).1 E.B ⟨hLength.le, le_rfl⟩) (Y.ordinary j hj).2, hCapRim]
  · intro m i
    rw [hRim ((hPolar m i).1 E.B ⟨hLength.le, le_rfl⟩) ((Y.coupled m).2 i), hCapRim]

end QG.Scalar.Measurements.Stations
