import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedRadial
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarRead

/-! The vacuum radial lapse equation with its regular vertex value. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed QuotientPoint movePoints polarFrame radialMap)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private entry from QG.Scalar.Geometry.Spacetime.MetricDifferential
open private flatFaceClockVector flatFaceRadialVector from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private flatPolar_eq_of_deriv_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarRead
open private flatRicci_metricPair_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private SeedDiamondRawInputs.seedRicci_lapse_row from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

/-- Both lapse reads vanish on every positive cut of the marked vacuum
face. The radial equation fixes them by the regular vertex value. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarLapse_zero
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ V : SeedMasterMove P hχ hz (A-R),
        let v := movePoints D.g D.field (A-R) V.ξ
        ∀ r ∈ Ioc 0 D.rim, ∀ n : Space3, ‖n‖ = 1 →
          flatRicciLapse D v.1 ((0,r),n) = 0 ∧ seedRicciLapse D v.1 ((0,r),n) = 0 := by
  intro D J R A hR hA V v r hr n hn
  let q (s : ℝ) : QuotientPoint := (0,s)
  let K (s : ℝ) : Tensor := s^2 • V.K (q s,n)
  let L (s : ℝ) := -metricPair (K s) flatFaceClockVector (flatFaceRadialVector n)
  obtain ⟨δ,hδ,_,hVac,_⟩ := P.vacuum_incoming
  have hFlat (s : ℝ) (hs : q s ∈ D.patch) : flatRicciLapse D v.1 (q s,n) = L s := by
    change -metricPair (v.1 (radialMap D.q (q s) n)) flatFaceClockVector (flatFaceRadialVector n) = _
    rw [V.metric (q s) hs n hn]
  have hSeed (s : ℝ) (hs : q s ∈ D.patch) : seedRicciLapse D v.1 (q s,n) = L s := by
    have hk : D.k (q s) = 1 :=
      (hVac 0 ⟨neg_lt_zero.mpr hδ,hδ⟩ s hs.2.1 hs.2.2.le).2.1
    have hC : polarFrame D.q (q s) n (1,0) 0 = flatFaceClockVector := by
      rw [P.vacuum_patch_frame hχ hz (q s) hs]
      simp [flatFaceClockVector]
    have hR' : polarFrame D.q (q s) n (0,1) 0 = flatFaceRadialVector n := by
      rw [P.vacuum_patch_frame hχ hz (q s) hs]
      simp [flatFaceRadialVector]
    unfold seedRicciLapse
    rw [hC,hR',hk,div_one]
    exact hFlat s hs
  have hL₀ : L 0 = 0 := by simp [L,K,metricPair]
  have hK₀ : ContDiffAt ℝ 1 K 0 := by
    have ha : q 0 ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
    have hLine : ContDiffAt ℝ 1 (fun s => (q s,n)) 0 :=
      (contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const
    exact (contDiffAt_id.pow 2).smul ((V.metricSmooth (q 0) ha le_rfl n 1).comp 0 hLine)
  have hPair : ContDiffAt ℝ 1 (fun s => metricPair (K s) flatFaceClockVector (flatFaceRadialVector n)) 0 :=
    flatRicci_metricPair_contDiffAt (fun i j => (entry i j).contDiff.contDiffAt.comp 0 hK₀)
      contDiffAt_const contDiffAt_const
  have hL : ContinuousAt L 0 := hPair.neg.continuousAt
  have hD (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : HasDerivAt L 0 s := by
    have hp : q s ∈ D.patch := D.chart.2.1 hs
    have h := SeedDiamondRawInputs.seedRicci_lapse_row P hχ hz hR hA V.gauge V.bondi hp hn
    have hφ : deriv (fun t => D.φ (0,t)) s = 0 := (P.vacuum_bondiDerivatives hχ hz s hs).1
    rw [hφ,mul_zero,zero_mul] at h
    apply h.congr_of_eventuallyEq
    have hq : Continuous q := continuous_const.prodMk continuous_id
    filter_upwards [hq.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)] with t ht
    exact (hSeed t ht).symm
  have hZero := flatPolar_eq_of_deriv_eq hL₀ hL.continuousWithinAt
    continuousAt_const.continuousWithinAt hD (fun s _ => hasDerivAt_const s (0 : ℝ))
  have hp : q r ∈ D.patch := D.chart.2.1 hr
  exact ⟨(hFlat r hp).trans (hZero hr),(hSeed r hp).trans (hZero hr)⟩

/-- The literal flat lapse entry vanishes on the original vacuum cut for
the selected signed Green move. -/
theorem SeedDiamondRawInputs.signedGreen_flatRicciLapse_zero
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ V : SeedMasterMove P hχ hz (A-R),
        let v := movePoints D.g D.field (A-R) V.ξ
        ∀ r ∈ Ioc 0 D.rim, ∀ n : Space3, ‖n‖ = 1 → flatRicciLapse D v.1 ((0,r),n) = 0 := by
  intro D J R A hR hA V v r hr n hn
  exact (P.signedGreen_flatKomarLapse_zero hχ hz hR hA V r hr n hn).1

end QG.Scalar.Laboratory
