import QG.Scalar.Measurements.Stations.Optics.StationOpticalCurve

/-! The optical time direction is future timelike on the signed square. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations QG.Scalar.Laboratory ScalarModel ScalarModel.Null Set
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem flight_frame_time_causal {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b τ ε : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
    (S : FacePastSphericalFields D) (hSlab : D.slab = Ioo (-τ) τ)
    {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : QuotientPoint} (hp : p ∈ stationOpticalSquare ε) :
    let t := fderiv ℝ F p (1,0)
    let a := singletonLapse e z (F p) / singletonPsi e z (F p)^2
    0 < t.1 ∧ |t.2 + singletonShift e z (F p)*t.1| < a*t.1 := by
  intro t a
  let q := F p
  let β := singletonShift e z q
  let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
  let U : QuotientPoint := fderiv ℝ F p (1, 1)
  let V : QuotientPoint := fderiv ℝ F p (1, -1)
  change 0 < t.1 ∧ |t.2 + β * t.1| < a * t.1
  have hSource := A.image p hp
  have hDate : q.1 ∈ D.slab := by
    rw [hSlab]
    exact A.date _ hSource
  obtain ⟨hPsi, hLapse, hShift⟩ := S.stationOpticalParity hDate q.2
  have hReflect : v (q.1, -q.2) = a - β := by
    change singletonLapse e z (q.1, -q.2) / singletonPsi e z (q.1, -q.2)^2 +
      singletonShift e z (q.1, -q.2) = a - β
    rw [hPsi, hLapse, hShift, sub_eq_add_neg]
  obtain ⟨hU, hV, hOut, hIn⟩ :
      0 < U.1 ∧ 0 < V.1 ∧ U.2 = v (q.1, -q.2) * U.1 ∧ V.2 = -v q * V.1 :=
    A.jets p hp
  have ha : 0 < a := div_pos (A.pos _ hSource).2.1 (sq_pos_of_pos (A.pos _ hSource).1)
  have hOutShift : U.2 + β * U.1 = a * U.1 := by
    rw [hOut, hReflect]
    ring
  have hInShift : V.2 + β * V.1 = -(a * V.1) := by
    change V.2 = -(a + β) * V.1 at hIn
    rw [hIn]
    ring
  have hDirections : ((1, 0) : QuotientPoint) + (1, 0) = (1, 1) + (1, -1) := by
    ext <;> norm_num
  have hSum : t + t = U + V := by
    simpa only [map_add] using congrArg (fun w => fderiv ℝ F p w) hDirections
  have hTime : t.1 + t.1 = U.1 + V.1 := congrArg Prod.fst hSum
  have hSpace : t.2 + t.2 = U.2 + V.2 := congrArg Prod.snd hSum
  have hScaledTime : a * t.1 + a * t.1 = a * U.1 + a * V.1 := by
    rw [← mul_add, ← mul_add, hTime]
  have hShiftedSpace : (t.2 + β * t.1) + (t.2 + β * t.1) = a * U.1 - a * V.1 := by
    calc
      _ = (t.2 + t.2) + β * (t.1 + t.1) := by ring
      _ = (U.2 + β * U.1) + (V.2 + β * V.1) := by rw [hTime, hSpace]; ring
      _ = _ := by rw [hOutShift, hInShift, sub_eq_add_neg]
  refine ⟨by linarith only [hTime, hU, hV], abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hScaledTime, hShiftedSpace, mul_pos ha hU]
  · linarith only [hScaledTime, hShiftedSpace, mul_pos ha hV]

end QG.Scalar.Fields
