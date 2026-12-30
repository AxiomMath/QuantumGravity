import QG.Scalar.Measurements.Stations.Ward.StationWardOriginal
import QG.Scalar.Measurements.Stations.Ward.StationWardReadWindow
import QG.Scalar.Measurements.Stations.Ward.StationWardJets

/-! Ordinary bounds on the original field control the master jets
and retain the radial gain for the signed comparison. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

namespace StationRankCone.WardRadial

variable {C : StationRankCone D B θ u v H} {ψ : QuotientPoint → ℝ}
  {n m : ℕ} {A : ℝ}

/-- The Green variation agrees with the original field on a time
neighbourhood of each positive-radius support point. -/
theorem jets (regular : C.WardRadial ψ n m A) (hA : 0 ≤ A)
    {T h : ℝ} (cut : StationWaveWindow 0 T h ψ) (hb : h < b) :
    C.WardJets ψ n m (A*b) := by
  intro w hw Z hZ i q hq hr
  have germ := (hZ.window cut hb i hr).1 q.1 hq
  obtain ⟨smooth,bound⟩ := regular w hw i q hq hr
  refine ⟨smooth.congr_of_eventuallyEq germ,?_⟩
  intro j hj
  rw [germ.iteratedDeriv_eq j]
  obtain ⟨ht,_,inside⟩ := cut.support q hq
  have radius : q.2 ≤ b := by linarith only [ht,inside,hb]
  refine (bound j hj).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left radius hA) (Real.sqrt_nonneg _)

/-- The zeroth time jet pays one factor of r for each label at
any larger energy order. -/
theorem value (regular : C.WardRadial ψ n m A) (hA : 0 ≤ A)
    {J : ℕ} (hJ : m ≤ J) {w : Label} (hw : Annular (amplitude c.hbar w))
    {M : ℝ} (price : xNorm J (energyData c w) ≤ M) (i : ModeIndex)
    {r : ℝ} (hr : 0 < r) :
    let Y := flightFrameWardRead C (faceWardVariation (C.P.realize hχ C.hz) w) i
    ∀ t : ℝ, (t,r) ∈ tsupport ψ →
      ContDiffAt ℝ ∞ (fun s => Y (s,r)) t ∧ |Y (t,r)| ≤ A * M * r := by
  intro Y t ht
  obtain ⟨smooth,bound⟩ := regular w hw i (t,r) ht hr
  have h := bound 0 (Nat.zero_le _)
  rw [iteratedDeriv_zero] at h
  have cost := (lower_X hJ (Canonical.CarrierLabels.smoothLabels c w J)).2.trans price
  have weight : 1 ≤ (1+(i.degree:ℝ))^n :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine ⟨smooth,h.trans ?_⟩
  exact (div_le_self (mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) hr.le) weight).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost hA) hr.le)

end StationRankCone.WardRadial

end QG.Scalar.Measurements.Stations
