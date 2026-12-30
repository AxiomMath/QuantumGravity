import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinate
import QG.Scalar.Measurements.Stations.Optics.StationOpticalMatch
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationLaunchOptical
import QG.Scalar.Measurements.Stations.Optics.StationLaunchInverse
import QG.Scalar.Measurements.Stations.Optics.StationLaunchDomainArcs

/-! Identification of the optical face and openness of the physical launch sites. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open NativePilotAdmission (grazingUnitRadius grazingUnitRadius_norm grazingUnitRadius_scale)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The optical ray is the marked face, and its positive inner triangle
projects into the open domain of the original canonical diamond. -/
theorem StationOpticalSlice.launchDomain {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {b : ℝ} (P : SeedDiamondRawInputs e z τ b) (hb : 2*b < ε)
    (hArc : ∀ r ∈ Icc 0 P.rim, P.q (0,r) ∈ Icc 0 (2*b) ×ˢ Icc 0 b) :
    let D := P.realize hχ hz
    (∀ r ∈ Ioo 0 b, let a := stationOpticalRadius e z F (b-r,r)
      a ∈ Ioo 0 D.rim ∧ D.q (0,a) = F (b-r,r)) ∧
    ∀ p : QuotientPoint, 0 < p.1 → 0 < p.2 → p.1+p.2 < b →
      ∀ n : Space3, ‖n‖ = 1 → radialMap F p n ∈ D.domain := by
  intro D
  have hb' : b < ε := by linarith [P.radius_pos]
  have hbMem : b ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr A.width).trans P.radius_pos,hb'⟩
  let R (r : ℝ) := stationOpticalRadius e z F (b-r,r)
  obtain ⟨J,hJ,hConvex,hSub,hSmooth,hDeriv,hZero,hRim⟩ := A.incomingRadius hχ hz P hb'
  have hMono : StrictMonoOn R J := strictMonoOn_of_deriv_pos hConvex hSmooth.continuousOn
    (fun r hr => hDeriv r (interior_subset hr))
  have hRMem (r : ℝ) (hr : r ∈ Icc 0 b) : R r ∈ Icc 0 P.rim := by
    have hLower := hMono.monotoneOn (hSub ⟨le_rfl,P.radius_pos.le⟩) (hSub hr) hr.1
    have hUpper := hMono.monotoneOn (hSub hr) (hSub ⟨P.radius_pos.le,le_rfl⟩) hr.2
    exact ⟨hZero ▸ hLower,hRim ▸ hUpper⟩
  let W : Set QuotientPoint := (fun a => (A.y,a)) ⁻¹' A.H.source
  have hW : IsOpen W := A.H.open_source.preimage (continuous_const.prodMk continuous_id)
  have hRaw (r : ℝ) (hr : r ∈ Icc 0 P.rim) : P.q (0,r) ∈ W := by
    obtain ⟨ht,hs⟩ := hArc r hr
    exact A.original _ ⟨⟨(neg_lt_zero.mpr A.width).trans_le ht.1,ht.2.trans_lt hb⟩,
      ⟨(neg_lt_zero.mpr A.width).trans_le hs.1,hs.2.trans_lt hb'⟩⟩
  obtain ⟨hClock,_⟩ := P.stationOpticalMatch hχ hz hW hRaw
    (fun a ha => (A.slope a ha).1.differentiableWithinAt)
    (fun t ht => A.axis t ht) (fun a ha => (A.slope a ha).2.2.1)
  have hSquare (p : QuotientPoint) (ht : p.1 ∈ Icc 0 b) (hr : p.2 ∈ Icc 0 b) :
      p ∈ stationOpticalSquare ε :=
    ⟨⟨(neg_lt_zero.mpr A.width).trans_le ht.1,ht.2.trans_lt hb'⟩,
      ⟨(neg_lt_zero.mpr A.width).trans_le hr.1,hr.2.trans_lt hb'⟩⟩
  have hFace (r : ℝ) (hr : r ∈ Icc 0 b) : P.q (0,R r) = F (b-r,r) := by
    have ha := hRMem r hr
    have hp := hSquare (b-r,r) ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩ hr
    have hLeft := A.recover (hRaw _ ha) b
    have hAreal := (P.stationOpticalRaw hχ hz).1 (0,R r) ⟨P.zero_u,P.arc ha⟩ ha.1
    rw [hClock (R r) ha,A.initial hbMem,sub_self,hAreal] at hLeft
    have hRight := A.recover (A.image _ hp) b
    have hSum : (b-r,r).1 + (b-r,r).2 = b := by dsimp; ring
    rw [A.clock _ hp,hSum,sub_self] at hRight
    exact hLeft.symm.trans hRight
  have hTip : F (b,0) = (P.future,0) := by
    have h := hFace 0 ⟨le_rfl,P.radius_pos.le⟩
    rw [show R 0 = 0 from hZero,sub_zero,P.tip] at h
    exact h.symm
  constructor
  · intro r hr
    have hr' : r ∈ Icc 0 b := Ioo_subset_Icc_self hr
    change R r ∈ Ioo 0 P.rim ∧ P.q (0,R r) = F (b-r,r)
    have hLower := hMono (hSub ⟨le_rfl,P.radius_pos.le⟩) (hSub hr') hr.1
    have hUpper := hMono (hSub hr') (hSub ⟨P.radius_pos.le,le_rfl⟩) hr.2
    exact ⟨⟨hZero ▸ hLower,hRim ▸ hUpper⟩,hFace r hr'⟩
  · intro p hp₁ hp₂ hSum n hn
    let V : Set QuotientPoint := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1+q.2 < b}
    have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have hpV : p ∈ V := ⟨hp₁,hp₂,hSum⟩
    have hInside : V ⊆ stationOpticalSquare ε := by
      intro q hq
      obtain ⟨hq₁,hq₂,hqSum⟩ : 0 < q.1 ∧ 0 < q.2 ∧ q.1+q.2 < b := hq
      exact hSquare q ⟨hq₁.le,by linarith⟩ ⟨hq₂.le,by linarith⟩
    have hOpen : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
    obtain ⟨hImage,_,_,_⟩ := stationLaunchInverse (hV.mem_nhds hpV)
      (A.launchInj.mono hInside) (A.smooth.contDiffAt (hOpen.mem_nhds (hInside hpV)))
      (A.launchDerivative (hInside hpV))
    let toQuot (q : Four) : QuotientPoint := (q.1,‖q.2‖)
    have hContinuous : Continuous toQuot := continuous_fst.prodMk continuous_snd.norm
    have hAt : toQuot (radialMap F p n) = F p := by
      apply Prod.ext
      · rfl
      · change ‖(F p).2 • n‖ = (F p).2
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (A.radius p (hInside hpV) hp₂),hn,mul_one]
    rw [D.diamond]
    apply mem_interior_iff_mem_nhds.mpr
    have hNear := hContinuous.continuousAt.preimage_mem_nhds
      (show F '' V ∈ 𝓝 (toQuot (radialMap F p n)) by rw [hAt]; exact hImage)
    filter_upwards [hNear] with y hy
    change toQuot y ∈ F '' V at hy
    obtain ⟨q,hq,hEq⟩ := hy
    have hqSquare := hInside hq
    obtain ⟨hq₁,hq₂,hqSum⟩ : 0 < q.1 ∧ 0 < q.2 ∧ q.1+q.2 < b := hq
    have hRad : (F q).2 = ‖y.2‖ := congrArg Prod.snd hEq
    have hy₀ : y.2 ≠ 0 := norm_pos_iff.mp (hRad ▸ A.radius q hqSquare hq₂)
    have hSite : radialMap F q (grazingUnitRadius y.2) = y := by
      apply Prod.ext
      · exact congrArg (fun a : QuotientPoint => a.1) hEq
      · change (F q).2 • grazingUnitRadius y.2 = y.2
        rw [hRad,grazingUnitRadius_scale hy₀]
    have hReach := A.launchReaches hχ hz P hb' hTip q hq₁.le hq₂ hqSum.le _
      (grazingUnitRadius_norm hy₀)
    rw [hSite] at hReach
    exact hReach

end QG.Scalar.Measurements.Stations
