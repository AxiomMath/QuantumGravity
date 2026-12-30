import QG.Scalar.Measurements.Stations.Variation.StationChangeChart
import QG.Scalar.Measurements.Stations.Variation.StationChangeJet

/-! The signed physical Jacobian of the original incoming chart on the equator. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open NativePilotAdmission (pilotRadialADM)
open private matchedPolar_radial matchedRadialLinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private seedShift_zero_at_equator from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal
open private vacuum_axis_norm from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The orientation of the incoming chart gives the negative sign. -/
theorem StationProbeChart.momentumJacobian
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b d t ε : ℝ} {χ : Test} {θ : Param} {P : SeedDiamondRawInputs e z τ b}
    {Q F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hf : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 → P.q (Q p) = F p)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {r : ℝ} (ht : t < 0) (hd : r < d) (hr : r ∈ Ioo 0 ε) :
    let p : QuotientPoint := (0,r)
    let a := Q p
    let T := fderiv ℝ P.q a (1,0)
    let R := fderiv ℝ P.q a (0,1)
    (T.1*R.2 - T.2*R.1) / P.fields.k a =
      -1 / (singletonLapse e z p * singletonPsi e z p ^ 2) := by
  intro p a T R
  let ψ := singletonPsi e z p
  let α := singletonLapse e z p
  let σ := ψ^2 / α
  let β := P.fields.V a / a.2
  have hDate : t < p.1 := ht
  have hCut : p.1 + p.2 < d := by simpa [p] using hd
  obtain ⟨hQ,ha,haPos,_⟩ := h.interior p hDate.le hCut.le hr.1
  obtain ⟨hF,hRadius⟩ := h.changeRadius hχ hz hf hDate hCut hr.1
  have hr' : r ∈ stationOpticalInterval ε := ⟨(neg_lt_zero.mpr A.width).trans hr.1,hr.2⟩
  have hp : p ∈ stationOpticalSquare ε := ⟨⟨neg_lt_zero.mpr A.width,A.width⟩,hr'⟩
  have hPoint : P.q a = p := hF.eq_of_nhds.trans (A.equator r hr')
  obtain ⟨hψ,hα,_⟩ := A.pos p (A.original p hp)
  change 0 < ψ at hψ
  change 0 < α at hα
  obtain ⟨hFR,hFT,hFRad⟩ := stationChange_jet hχ hz P A hr
  have hZero : fderiv ℝ (fun s => (Q s).2) p (1,0) = 0 := by
    rw [hRadius.fderiv_eq]
    exact hFRad
  obtain ⟨ρ,hQT,hQR⟩ := h.changeDirections hDate.le hCut.le hr.1 hZero
  have hP : DifferentiableAt ℝ P.q a :=
    (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)).differentiableAt (by norm_num)
  have hChain : fderiv ℝ F p = (fderiv ℝ P.q a).comp (fderiv ℝ Q p) := by
    rw [← hF.fderiv_eq, fderiv_comp p hP (hQ.differentiableAt (by norm_num))]
  have hTime : fderiv ℝ P.q a (-ρ,0) = (σ,0) := by
    rwa [hChain, ContinuousLinearMap.comp_apply, hQT] at hFT
  have hRadial : fderiv ℝ P.q a (-ρ,ρ*β) = (0,1) := by
    rwa [hChain, ContinuousLinearMap.comp_apply, hQR] at hFR
  have hTimeLin : -ρ • T = (σ,0) := by
    rw [← map_smul, show -ρ • ((1,0) : QuotientPoint) = (-ρ,0) by simp [Prod.smul_mk,smul_eq_mul]]
    exact hTime
  have hRadialLin : -ρ • T + (ρ*β) • R = (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    rw [show -ρ • ((1,0) : QuotientPoint) + (ρ*β) • ((0,1) : QuotientPoint) =
      (-ρ,ρ*β) by simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]]
    exact hRadial
  have hT₁ : (-ρ)*T.1 = σ := congrArg Prod.fst hTimeLin
  have hT₂ : (-ρ)*T.2 = 0 := congrArg Prod.snd hTimeLin
  have hR₂ : (ρ*β)*R.2 = 1 := by
    have he : (-ρ)*T.2 + (ρ*β)*R.2 = 1 := congrArg Prod.snd hRadialLin
    simpa only [hT₂,zero_add] using he
  have hDet : ρ^2*β*(T.1*R.2 - T.2*R.1) = -σ := by
    calc
      _ = -(((-ρ)*T.1)*((ρ*β)*R.2) - ((-ρ)*T.2)*((ρ*β)*R.1)) := by ring
      _ = _ := by rw [hT₁,hT₂,hR₂]; ring
  let n := QG.ScalarModel.axis (0 : Axis)
  have hn : ‖n‖ = 1 := vacuum_axis_norm 0
  have hτ : (0 : ℝ) ∈ Ioo (-τ) τ := by
    have hτ' := P.future_mem.1.trans P.future_mem.2
    exact ⟨neg_lt_zero.mpr hτ',hτ'⟩
  have hShift : singletonShift e z p = 0 := seedShift_zero_at_equator hz (P.regular 0 hτ) r
  obtain ⟨_,_,_,_,_,_,_,hMetric,_,_⟩ := seedRaw_regularFields (e := e) hχ hz P.regular
  have hRaw := (hMetric p ⟨hτ,mem_univ _⟩ hr.1 n hn).1
  have hRawAt : Canonical.waitMetric e [(z,0)] 0 (radialMap P.q a n) =
      pilotRadialADM ψ α (singletonShift e z p) n := by
    rwa [radialMap,hPoint]
  have hFrame : polarFrame P.q a n (-ρ,0) 0 = (σ,0) := by
    rw [matchedPolar_radial hP, hTime]
    simp [matchedRadialLinear]
  have hADM : metricPair (pilotRadialADM ψ α (singletonShift e z p) n)
      (σ,0) (σ,0) = -α^2*σ*σ := by
    simpa [hShift] using radialADMBilinear ψ α (singletonShift e z p) p.2 hn (σ,0) (σ,0) 0 0
  have hBondi : metricPair (Canonical.waitMetric e [(z,0)] 0 (radialMap P.q a n))
      (σ,0) (σ,0) = -P.fields.k a * (β*(-ρ)*(-ρ)) := by
    simpa [hFrame,β] using (P.fields.metric a ha haPos n hn).2 (-ρ,0) (-ρ,0) 0 0
  rw [hRawAt,hADM] at hBondi
  have hScale : α^2*σ*σ = ψ^4 := by
    dsimp only [σ]
    field_simp [hα.ne']
  have hWeight : (ρ^2*β)*P.fields.k a = ψ^4 := by
    linear_combination hBondi + hScale
  have hFactor : ρ^2*β ≠ 0 := by
    intro he
    rw [he,zero_mul] at hWeight
    exact (pow_ne_zero 4 hψ.ne') hWeight.symm
  calc
    _ = (ρ^2*β*(T.1*R.2 - T.2*R.1)) / (ρ^2*β*P.fields.k a) :=
      (mul_div_mul_left _ _ hFactor).symm
    _ = -σ / ψ^4 := by rw [hDet,hWeight]
    _ = _ := by
      change -(ψ^2 / α) / ψ^4 = -1 / (α * ψ^2)
      field_simp [hα.ne',hψ.ne']

end QG.Scalar.Measurements.Stations
