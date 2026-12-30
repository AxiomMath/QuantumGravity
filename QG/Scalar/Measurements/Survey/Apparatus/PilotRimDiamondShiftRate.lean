import QG.Scalar.Measurements.Survey.Apparatus.PilotRimShiftRate
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeParity
import QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

/-! The signed shift-strain equation on the original seed diamond. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical NativePilotAdmission QG.Scalar.Geometry.ADM
open QG.Canonical.BH.FractionSymbol
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper
open private radial_block_pos from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeParity

private theorem rimSeed_diamond_scalar_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    {D : Canonical.Null.Diamond e b z} {χ : Test} {p : Param} (hz : Seed c χ p z)
    (ht : (0 : ℝ) ∈ D.slab) (y : Space3) : D.field (0,y) = 0 := by
  obtain ⟨d,hd,hSmooth,hSize,_⟩ := diamond_regular_date ht
  have hStart : Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [Canonical.restart, Canonical.follow]
  have hZero := (RegularSlices.fields_congr
    (e.evolution _ d hSmooth hSize hd).1.1).1
  have hz₀ : position (energyData c z) sc = 0 := by
    change (Energy.data (energyData c z)).phi = 0
    rw [Energy.data_energyData]
    simp [QG.Geometry.fields,hz.1]
  change position (e.flow (Canonical.restart e [(z,0)] 0) 0) sc y = 0
  rw [hZero,hStart,hz₀]
  rfl

/-- On any matching radial chart of the actual seed diamond, the
original ADM equation determines the date derivative of the shift
through its radial strain. The seed fixes the initial extrinsic
curvature and the spatial scalar gradient to zero. -/
theorem rimSeed_diamond_shiftRate_strain {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    {D : Canonical.Null.Diamond e b z} {χ : Test} {p : Param} (hz : Seed c χ p z)
    (A : PilotRadialADM D) {r : ℝ} (hr : 0 < r) (hA : (0,r) ∈ A.region) :
    let U (s : ℝ) := deriv (fun t => A.shift (t,s)) 0
    deriv U r - U r / r = -(A.lapse (0,r) / A.ψ (0,r)^4) *
      rimTraceFreeSpatialSource (fun y => A.ψ (0,‖y‖)) (fun y => A.lapse (0,‖y‖))
        (radialPoint r) := by
  let y := radialPoint r
  let q : Four := (0,y)
  let ρ (w : Four) := (w.1,‖w.2‖)
  let h := rimRadialSpatial A.ψ
  let n (w : Four) := A.lapse (ρ w)
  let v := rimRadialShift A.shift
  have hy : ‖y‖ = r := norm_radialPoint_of_pos hr
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ hr.ne')
  have hρq : ρ q = (0,r) := by simp [ρ,q,hy]
  have hρ : ContDiffAt ℝ 2 ρ q :=
    contDiffAt_fst.prodMk ((contDiffAt_norm ℝ hy₀).comp q contDiffAt_snd)
  have hAt := A.open_region.mem_nhds hA
  have hψ := A.ψ_smooth.contDiffAt hAt
  have hN := A.lapse_smooth.contDiffAt hAt
  have hV := A.shift_smooth.contDiffAt hAt
  have hρNear : ∀ᶠ w in 𝓝 q, ρ w ∈ A.region := by
    apply hρ.continuousAt.tendsto.eventually
    rwa [hρq]
  have hNorm : ContDiffAt ℝ 2 (fun w : Four => ‖w.2‖) q :=
    (contDiffAt_norm ℝ hy₀).comp q contDiffAt_snd
  have hReg : RegularADM h n v q := by
    refine ⟨?_, (hρq.symm ▸ hN).comp q hρ, ?_, ?_⟩
    · intro i j
      have hs := ((hρq.symm ▸ hψ).comp q hρ).pow 4
      have hd := hs.mul (contDiffAt_const (c := (1 : Mat3) i j))
      change ContDiffAt ℝ 2 (fun p => A.ψ (ρ p)^4 * (1 : Mat3) i j) q
      exact hd
    · intro i
      have hc : ContDiffAt ℝ 2 (fun w : Four => w.2 i) q :=
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.contDiffAt.comp q contDiffAt_snd
      have hs := ((hρq.symm ▸ hV).comp q hρ).mul
        ((hNorm.inv (norm_ne_zero_iff.mpr hy₀)).mul hc)
      have he : v i = fun w => A.shift (ρ w) * (‖w.2‖⁻¹ * w.2 i) := by
        funext w
        simp only [v,rimRadialShift,ρ,grazingUnitRadius,PiLp.smul_apply,smul_eq_mul]
      rw [he]
      exact hs
    · filter_upwards [hρNear] with w hw
      exact ⟨radial_block_pos (A.ψ_pos _ hw), A.lapse_pos _ hw⟩
  have h0 : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hShift₀ : ∀ᶠ s in 𝓝 r, A.shift (0,s) = 0 := by
    have hp : Continuous (fun s : ℝ => ((0 : ℝ),s)) := continuous_const.prodMk continuous_id
    filter_upwards [hp.continuousAt.tendsto.eventually hAt,Ioi_mem_nhds hr] with s hs hs₀
    exact (rimSeed_radialDateJet hz A hs₀ hs).1
  have hEquator (i : Axis) : (fun u : Space3 => v i (0,u)) =ᶠ[𝓝 y] fun _ => 0 := by
    have he : Tendsto (norm : Space3 → ℝ) (𝓝 y) (𝓝 r) := hy ▸ continuous_norm.continuousAt
    filter_upwards [he.eventually hShift₀] with u hu
    simp only [v,rimRadialShift,hu,zero_mul]
  have hShiftNow (i : Axis) : v i q = 0 := (hEquator i).eq_of_nhds
  have hShiftSpatial (i j : Axis) : d4 (v i) j.succ q = 0 := by
    rw [d4_space ((hReg.shift i).differentiableAt two_ne_zero)]
    change (fderiv ℝ (fun u => v i (0,u)) y) (axis j) = 0
    rw [(hEquator i).fderiv_eq]
    simp
  have hEven (i j : Axis) : (fun t : ℝ => h (-t,y) i j) =ᶠ[𝓝 0] fun t => h (t,y) i j := by
    have he : Continuous (fun t : ℝ => (t,r)) := continuous_id.prodMk continuous_const
    have hm : Continuous (fun t : ℝ => (-t,r)) := continuous_neg.prodMk continuous_const
    have hm₀ : (-0,r) ∈ A.region := by simpa only [neg_zero] using hA
    filter_upwards [D.regular.1.mem_nhds h0,he.continuousAt.tendsto.eventually hAt,
      hm.continuousAt.tendsto.eventually (A.open_region.mem_nhds hm₀)] with t ht hs hm'
    simp only [h,rimRadialSpatial,hy,(rimSeed_radialDateParity hz A ht hr hs hm').1]
  have hSpaceTime (i j : Axis) : d4 (fun w => h w i j) 0 q = 0 := by
    rw [d4_time ((hReg.spatial i j).differentiableAt two_ne_zero)]
    have he := (hEven i j).deriv_eq
    rw [deriv_comp_neg (fun t => h (t,y) i j) 0,neg_zero] at he
    linarith
  have hSecond (i j : Axis) : secondForm h n v q i j = 0 := by
    simp only [secondForm,lapseCurvature,normalD,shiftLower,hShiftNow,hShiftSpatial,
      hSpaceTime,zero_mul,mul_zero,Finset.sum_const_zero,sub_zero,zero_div]
  have hScalar (i : Axis) : d4 D.field i.succ q = 0 := by
    obtain ⟨d,hd,hSmooth,hSize,ht⟩ := diamond_regular_date h0
    obtain ⟨J,hJ,hJt,hRegular⟩ := (e.regularSlices _ d hSmooth hSize hd).smooth
    have hD : DifferentiableAt ℝ D.field (0,y) :=
      (hRegular.scalar.contDiffAt ((hJ.prod isOpen_univ).mem_nhds
      (show q ∈ J ×ˢ univ from ⟨hJt (abs_le.mp ht),mem_univ _⟩))).differentiableAt
        (by norm_num)
    change d4 D.field i.succ (0,y) = 0
    rw [d4_space hD]
    rw [show (fun u => D.field (0,u)) = fun _ => 0 from funext (rimSeed_diamond_scalar_zero hz h0)]
    simp [partialD]
  have hMetric : admMetric h n v =ᶠ[𝓝 q] D.g := by
    filter_upwards [hρNear,hNorm.continuousAt.tendsto.eventually (lt_mem_nhds (hy ▸ hr))]
      with w hw hw₀
    exact (A.metric w.1 w.2 hw hw₀).symm
  have hEq : fieldEq c (admMetric h n v) D.field q = 0 :=
    (fieldEq_germ c hMetric EventuallyEq.rfl).trans (facePast_originalFieldEq h0)
  exact rimRadial_shiftRate_strain hr hV (hψ.differentiableAt two_ne_zero)
    (hN.differentiableAt two_ne_zero) (A.ψ_pos _ hA) hShift₀ hReg hSecond
    (hScalar 0) (hScalar 1) hEq

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
