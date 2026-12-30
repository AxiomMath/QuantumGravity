import QG.Scalar.Measurements.Survey.Rim.SeedInteriorJets
import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayFlow
import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiChart

/-! Joint radial coefficients from the original metric of the signed seed. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

theorem SeedBox.pilot_positive {B : SeedBox e hχ b τ center} {θ : Param}
    (hθ : θ ∈ closedBall center B.r) : 0 < θ.1 := by
  have h := mem_closedBall.mp hθ
  rw [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at h
  linarith only [h.1.1, B.positive.2.1]

theorem SeedBox.pilot_region (B : SeedBox e hχ b τ center) (θ : Param) :
    (B.A θ).region = Ioo (-τ) τ ×ˢ (univ : Set ℝ) := by
  obtain ⟨S,hS⟩ := B.spherical θ
  rw [hS]
  exact congrArg (fun J : Set ℝ => J ×ˢ (univ : Set ℝ)) (B.slab θ)

private theorem radial_metric_reads {ψ α V : ℝ} :
    let g := pilotRadialADM ψ α V (axis 0)
    g 1 1 = ψ ^ 4 ∧ g 0 1 = ψ ^ 4 * V ∧ g 0 0 = -α ^ 2 + ψ ^ 4 * V ^ 2 := by
  change (assemble (ψ ^ 4 • (1 : Mat3)) α (fun i => V * axis 0 i)) (Fin.succ 0) (Fin.succ 0) = ψ ^ 4 ∧
    (assemble (ψ ^ 4 • (1 : Mat3)) α (fun i => V * axis 0 i)) 0 (Fin.succ 0) = ψ ^ 4 * V ∧
    (assemble (ψ ^ 4 • (1 : Mat3)) α (fun i => V * axis 0 i)) 0 0 =
      -α ^ 2 + ψ ^ 4 * V ^ 2
  simp only [assemble, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
  simp [Matrix.one_apply, axis, pow_two, mul_assoc]

/-- On the positive signed seed set the actual light speed and shift are
jointly smooth in parameter, date and positive radius. -/
theorem SeedBox.pilot_radial_contDiffOn (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
    ContDiffOn ℝ ∞ (fun q : Param × Param => (B.A q.1).lightSpeed q.2) U ∧
    ContDiffOn ℝ ∞ (fun q : Param × Param => (B.A q.1).shift q.2) U := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let sample (q : Param × Param) : Param × Four := (q.1,q.2.1,q.2.2 • axis 0)
  let m (i j : Index) (q : Param × Param) := (B.D q.1).g (sample q).2 i j
  have hSample : ContDiff ℝ ∞ sample := by
    unfold sample
    fun_prop
  have hm (i j : Index) : ContDiffOn ℝ ∞ (m i j) U := by
    intro q hq
    have ht : (sample q).2.1 ∈ (B.D q.1).slab := (B.slab q.1).symm ▸ hq.2.1
    have h :=
      (seed_fields_contDiffAt_joint (P := B.prior hτ V I hI) E hLift hRadius
        (B.opened.inter (isOpen_lt continuous_const continuous_fst))
        (fun _ h => h.2) (fun θ h => B.label θ h.1) hq.1 ht).2 i j
    exact (h.comp q hSample.contDiffAt).contDiffWithinAt
  have hRead (q : Param × Param) (hq : q ∈ U) :
      let ψ := (B.A q.1).ψ q.2
      let α := (B.A q.1).lapse q.2
      let W := (B.A q.1).shift q.2
      m 1 1 q = ψ ^ 4 ∧ m 0 1 q = ψ ^ 4 * W ∧ m 0 0 q = -α ^ 2 + ψ ^ 4 * W ^ 2 := by
    have hr : 0 < q.2.2 := hq.2.2
    have hn : ‖q.2.2 • axis 0‖ = q.2.2 := by
      simp [norm_smul, Real.norm_of_nonneg hr.le, axis]
    have hu : grazingUnitRadius (q.2.2 • axis 0) = axis 0 := by
      rw [grazingUnitRadius, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hqR : q.2 ∈ (B.A q.1).region := by
      rw [B.pilot_region]
      exact ⟨hq.2.1,mem_univ _⟩
    have h := (B.A q.1).metric q.2.1 (q.2.2 • axis 0)
      (by rwa [hn]) (by rwa [hn])
    rw [hn,hu] at h
    simpa only [m,sample,h] using
      (radial_metric_reads (ψ := (B.A q.1).ψ q.2)
        (α := (B.A q.1).lapse q.2) (V := (B.A q.1).shift q.2))
  let shift (q : Param × Param) := m 0 1 q / m 1 1 q
  let vSq (q : Param × Param) := shift q ^ 2 - m 0 0 q / m 1 1 q
  have hPos (q : Param × Param) (hq : q ∈ U) :
      0 < (B.A q.1).ψ q.2 ∧ 0 < (B.A q.1).lapse q.2 := by
    have h : q.2 ∈ (B.A q.1).region := by
      rw [B.pilot_region]
      exact ⟨hq.2.1,mem_univ _⟩
    exact ⟨(B.A q.1).ψ_pos _ h,(B.A q.1).lapse_pos _ h⟩
  have hDen (q : Param × Param) (hq : q ∈ U) : m 1 1 q ≠ 0 :=
    (hRead q hq).1 ▸ pow_ne_zero _ (hPos q hq).1.ne'
  have hShift : ContDiffOn ℝ ∞ shift U := (hm 0 1).div (hm 1 1) hDen
  have hShiftEq (q : Param × Param) (hq : q ∈ U) :
      shift q = (B.A q.1).shift q.2 := by
    obtain ⟨h₁,h₂,_⟩ := hRead q hq
    dsimp only [shift]
    rw [h₁,h₂]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (hPos q hq).1.ne')
  have hSqEq (q : Param × Param) (hq : q ∈ U) :
      vSq q = ((B.A q.1).lightSpeed q.2)^2 := by
    obtain ⟨h₁,_,h₃⟩ := hRead q hq
    dsimp only [vSq]
    rw [hShiftEq q hq,h₁,h₃,PilotRadialADM.lightSpeed]
    field_simp [(hPos q hq).1.ne']
    ring
  have hVPos (q : Param × Param) (hq : q ∈ U) : 0 < (B.A q.1).lightSpeed q.2 :=
    div_pos (hPos q hq).2 (pow_pos (hPos q hq).1 _)
  have hSmoothSq : ContDiffOn ℝ ∞ vSq U := (hShift.pow 2).sub ((hm 0 0).div (hm 1 1) hDen)
  refine ⟨(hSmoothSq.sqrt (fun q hq => ?_)).congr ?_, hShift.congr (fun q hq => (hShiftEq q hq).symm)⟩
  · rw [hSqEq q hq]
    exact pow_ne_zero _ (hVPos q hq).ne'
  · intro q hq
    rw [hSqEq q hq, Real.sqrt_sq (hVPos q hq).le]

end QG.Scalar.Measurements.Stations
