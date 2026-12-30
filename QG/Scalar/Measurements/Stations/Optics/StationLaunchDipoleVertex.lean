import QG.Scalar.Measurements.Stations.Optics.StationLaunchDipoleMixed
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddField
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove

/-! The smooth vertex fixes the constant charge on each dipole leaf. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Canonical.Null (Diamond Bondi tangentMix)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterOddVertex_eq_jets from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddVertex

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The smooth axis trace of the actual Bondi shift sets its dipole charge to zero. -/
theorem stationLaunchDipole_radial (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ V : SeedMasterMove P hχ hz (A-R), ∀ i : Fin 3,
        let v := movePoints D.g D.field (A-R) V.ξ
        let U := seedMasterReadOddShift D modes (scalarDipoleMode i) v.1
        ∀ a ∈ D.patch, radialSliceDeriv U a = 0 := by
  intro D J R A hR hA V i v U
  let j := scalarDipoleMode i
  obtain ⟨_,_,_,_,_,W,hVertex,hRows⟩ := P.seedMaster_axisMetric hχ hz V.metricSmooth V.metric modes j
  let U₀ (q : QuotientPoint) := q.2 * W q
  have hU₀ (u : ℝ) (hu : u ∈ P.U) : ContDiffAt ℝ 2 U₀ (u,0) :=
    contDiffAt_snd.mul (hVertex u hu).2.2.2.2.2
  have hEq : EqOn U U₀ D.patch := fun q hq => (hRows q hq).2.2.2.2.2
  have hCharge : ∀ p ∈ D.patch, seedMasterOddQ D U p = 0 := by
    refine P.seedMaster_radial_zero hχ hz (seedMasterOddQ D U) (fun q hq => ?_) ?_
    · have hU := (P.signedGreen_seedMasterRegular hχ hz hR hA V.gauge hq modes j).2.2.2.2.2.2
      exact ⟨(seedMasterOddQ_contDiffAt D hq hU).differentiableAt two_ne_zero,
        (stationLaunchDipole_mixed P hχ hz hR hA V.gauge V.bondi hq i).deriv⟩
    · intro u hu
      have h₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
      have hAt : ((u,0) : QuotientPoint) ∈ P.U ×ˢ P.S := ⟨hu,h₀⟩
      have hK : ContinuousAt D.k (u,0) := P.fields.smooth.1.continuousOn.continuousAt
        ((P.open_u.prod P.open_s).mem_nhds hAt)
      let G (q : QuotientPoint) := q.2^4 * radialSliceDeriv U₀ q / D.k q
      have hG : ContinuousAt G (u,0) :=
        ((continuous_snd.continuousAt.pow 4).mul
          (radialSliceDeriv_contDiffAt (m := 1) (hU₀ u hu)).continuousAt).div hK
            (P.fields.k_pos (u,0) hAt).ne'
      have hLine : ContinuousAt (fun r : ℝ => ((u,r) : QuotientPoint)) 0 :=
        (continuous_const.prodMk continuous_id).continuousAt
      have hLimit : Tendsto (fun r => G (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Tendsto (fun r => G (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 (G (u,0))) :=
          (hG.comp hLine).tendsto.mono_left nhdsWithin_le_nhds
        simpa [G] using h
      refine hLimit.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT P.rim_pos] with r hr
      have hp : (u,r) ∈ D.patch := ⟨hu,P.arc ⟨hr.1.le,hr.2.le⟩,hr.1⟩
      simp only [G, seedMasterOddQ, (seedMasterOddVertex_eq_jets D.chart.1 hEq hp).1]
  intro p hp
  have h := hCharge p hp
  change p.2^4 * radialSliceDeriv U p / D.k p = 0 at h
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
    (D.chart.2.2.2 p hp).1.ne')).resolve_left (pow_ne_zero 4 hp.2.2.ne')

end QG.Scalar.Measurements.Stations
