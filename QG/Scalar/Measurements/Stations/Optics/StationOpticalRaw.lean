import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

/-! Read the areal radius and central clock from the normalized registered chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private seedUpper_metricScale from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private vacuum_axis_norm from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The sphere pairing fixes the areal radius and unit proper time fixes the axis derivative. -/
theorem SeedDiamondRawInputs.stationOpticalRaw
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → singletonPsi e z (P.q a)^2 * (P.q a).2 = a.2) ∧
      ∀ u ∈ P.U,
        HasDerivAt (fun s => (P.q (s,0)).1) (-(singletonLapse e z (P.q (u,0)))⁻¹) u := by
  obtain ⟨_,_,_,_,_,_,hPositive,hMetric,hCentre,_⟩ :=
    seedRaw_regularFields (e := e) hχ hz P.regular
  constructor
  · rintro ⟨u,r⟩ ha hr
    change 0 ≤ r at hr
    rcases eq_or_lt_of_le hr with hZero | hPos
    · subst r
      rw [(P.fields.vertex u ha.1).1, mul_zero]
    · let a : QuotientPoint := (u,r)
      let n := axis (0 : Axis)
      let Y := axis (1 : Axis)
      have hn : ‖n‖ = 1 := vacuum_axis_norm 0
      have hY : ‖Y‖ = 1 := vacuum_axis_norm 1
      have hInner : ⟪n,Y⟫_ℝ = 0 := by simp [n,Y,axis,EuclideanSpace.inner_single_left]
      have hRadial := (P.fields.orientation a ha hPos).1
      have hAt : P.q a ∈ Ioo (-τ) τ ×ˢ (univ : Set ℝ) := ⟨P.date a ha,mem_univ _⟩
      let ψ := singletonPsi e z (P.q a)
      have hψ : 0 < ψ := (hPositive _ hAt).1
      have hG := (hMetric (P.q a) hAt hRadial n hn).1
      have hFrame : polarFrame P.q a n 0 Y = (0,(P.q a).2 • Y) := by
        simp [polarFrame,hInner]
      have hSphere := (P.fields.metric a ha hPos n hn).2 0 0 Y Y
      have hAngular := radialADMBilinear ψ (singletonLapse e z (P.q a))
        (singletonShift e z (P.q a)) (P.q a).2 hn 0 0 Y Y
      have hSquare : (ψ^2 * (P.q a).2)^2 = a.2^2 := by
        simp only [hFrame,radialMap,hG] at hSphere
        have hEq := hAngular.symm.trans (by simpa [hInner] using hSphere)
        calc
          (ψ^2 * (P.q a).2)^2 = ψ^4 * (P.q a).2^2 := by ring
          _ = a.2^2 := by simpa [hInner,hY,real_inner_self_eq_norm_sq] using hEq
      exact (sq_eq_sq₀ (mul_nonneg (sq_nonneg ψ) hRadial.le) hPos.le).mp hSquare
  · intro u hu
    let T (s : ℝ) := (P.q (s,0)).1
    let α := singletonLapse e z (P.q (u,0))
    have hAt : (u,0) ∈ P.U ×ˢ P.S := ⟨hu,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
    have hDate : T u ∈ Ioo (-τ) τ := P.date (u,0) hAt
    have hα : 0 < α := (hPositive _ ⟨hDate,mem_univ _⟩).2
    obtain ⟨hRadius,hNeg,hUnit,_,_⟩ := P.fields.vertex u hu
    have hT : DifferentiableAt ℝ T u := by
      have hQ := P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hAt)
      have hLine : DifferentiableAt ℝ (fun s : ℝ => (s,(0 : ℝ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      change DifferentiableAt ℝ ((fun p : QuotientPoint => (P.q p).1) ∘
        (fun s : ℝ => (s,(0 : ℝ)))) u
      exact (hQ.fst.differentiableAt (by simp)).comp u hLine
    have hW : deriv (fun s => radialMap P.q (s,0) 0) u = (deriv T u,0) := by
      simpa only [T,radialMap,smul_zero] using
        (hT.hasDerivAt.prodMk (hasDerivAt_const u (0 : Space3))).deriv
    rw [hW] at hNeg hUnit
    change deriv T u < 0 at hNeg
    have hOnAxis : (T u,(0 : ℝ)) = P.q (u,0) := Prod.ext rfl hRadius.symm
    have hTime : metricPair (Canonical.waitMetric e [(z,0)] 0 (T u,0)) (1,0) (1,0) = -α^2 := by
      have h := (hCentre (T u) hDate).2
      change metricPair (Canonical.waitMetric e [(z,0)] 0 (T u,0)) (1,0) (1,0) =
        -(singletonLapse e z (T u,0))^2 at h
      rw [hOnAxis] at h
      exact h
    have hScale : ((deriv T u,0) : Four) = deriv T u • ((1,0) : Four) := by simp
    change metricPair (Canonical.waitMetric e [(z,0)] 0 (radialMap P.q (u,0) 0))
      (deriv T u,0) (deriv T u,0) = -1 at hUnit
    simp only [radialMap,smul_zero] at hUnit
    rw [hScale,seedUpper_metricScale,hTime] at hUnit
    have hSq : (α * (-deriv T u))^2 = (1 : ℝ)^2 := by
      linear_combination -hUnit
    have hProd := (sq_eq_sq₀ (mul_nonneg hα.le (neg_nonneg.mpr hNeg.le)) zero_le_one).mp hSq
    have hInv := congrArg (fun y : ℝ => α⁻¹ * y) hProd
    change α⁻¹ * (α * (-deriv T u)) = α⁻¹ * 1 at hInv
    rw [← mul_assoc,inv_mul_cancel₀ hα.ne',one_mul,mul_one] at hInv
    have hDeriv : deriv T u = -α⁻¹ := by
      simpa only [neg_neg] using congrArg Neg.neg hInv
    exact hDeriv ▸ hT.hasDerivAt

end QG.Scalar.Laboratory
