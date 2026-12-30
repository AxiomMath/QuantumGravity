import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanRateDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePhysicalJet

/-! The harmonic ADM inverse first jet on the actual old offer. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open ADM
open private rawMetricCauchyJet_space_of_density from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDensityCauchyJet
open private harmonicCauchy_source_linear_unique from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePhysicalJet
open private partialD_slice_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial

set_option maxRecDepth 5500
set_option maxHeartbeats 7500000

/-- Gauge uniqueness identifies the inverse Cauchy chart with the old
physical first jet. The tensor momentum is inverted on the very same
spacelike ADM slice. -/
theorem oldOffer_hasDensityCauchyJet (c : Constants) (Z : Development) (t : ℝ)
    (hReg : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
    (hMetric : ∀ x i j, DifferentiableAt ℝ (fun p => Z.1 p i j) (t,x))
    (hSym : ∀ x : Space3, ∀ᶠ p in 𝓝 ((t,x) : ScalarModel.Four), (Z.1 p).IsSymm) (hGauge : ∀ x, waveGauge Z.1 (t,x))
    (hADM : ∀ x, let p : ScalarModel.Four := (t,x)
      (spatialBlock (Z.1 p)).PosDef ∧ 0 < lapseOf (Z.1 p) ∧
      Z.1 p = assemble (spatialBlock (Z.1 p)) (lapseOf (Z.1 p)) (shiftOf (Z.1 p))) :
    HasDensityCauchyJet c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)) t Z := by
  let H (x : Space3) := offerDensityValues Z (t,x)
  let D (x : Space3) := offerDensityRates c Z (t,x)
  let φ (x : Space3) := Z.2 (t,x)
  have hAssemble (x : Space3) : Z.1 (t,x) = densityCauchyMetric (H x) := by
    change _ = assemble (spatialBlock (Z.1 (t,x))) (1 + (lapseOf (Z.1 (t,x)) - 1))
      (shiftOf (Z.1 (t,x)))
    rw [show 1 + (lapseOf (Z.1 (t,x)) - 1) = lapseOf (Z.1 (t,x)) by ring]
    exact (hADM x).2.2
  have hRates : DensityCauchySpatialRates H D φ :=
    ⟨fun x k i j => ((hReg.jets.metric x k i j)).symm,
     fun x k => (hReg.jets.lapse x k).symm, fun x k j => (hReg.jets.shift x k j).symm,
     fun x k => (hReg.jets.scalar x k).symm⟩
  refine ⟨hAssemble,fun _ => rfl,?_,?_⟩
  · intro x k
    let p : ScalarModel.Four := (t,x)
    let J (k : Index) := Gauge.matrixD Z.1 k p
    let F := rawMetricCauchyJet c (H x) (D x)
    let A := (Z.1 p)⁻¹
    have hPos := (hADM x).1
    have hN := (hADM x).2.1
    have hK : Kslice Z.1 p = canonicalSecondForm c.gamma (spatialBlock (Z.1 p))
        (densitized c Z.1 p) := by
      let h := spatialBlock (Z.1 p)
      have hh : (spatialBlock (Z.1 p)).IsSymm := Matrix.isHermitian_iff_isSymm.mp hPos.1
      have he : densitized c Z.1 p = legendreMomentum c.gamma h (Kslice Z.1 p) := by
        dsimp only [densitized,legendreMomentum,h]
        simp only [dot3_trace,hh.inv.eq]
      rw [he, canonicalSecondForm_legendreMomentum _ _ _ (QG.Geometry.gamma_pos c).ne' hPos]
    have hSpace (i : Axis) : J i.succ = F i.succ := by
      have hRaw := rawMetricCauchyJet_space_of_density c hRates x
        (fun i j => (hReg.metric i j).differentiable (by decide) x)
        (hReg.lapse.differentiable (by decide) x)
        (fun j => (hReg.shift j).differentiable (by decide) x) i
      rw [show F i.succ = _ from hRaw, ← funext hAssemble]
      ext j r
      rw [show J i.succ j r = _ from Gauge.matrixD_apply .., ← partialD_slice_eq (hMetric x j r)]
      rfl
    have hTime (i j : Axis) : J 0 i.succ j.succ = F 0 i.succ j.succ := by
      have hEntry := congrArg (fun q : Mat3 => q i j) hK
      change _ = rawMetricCauchyJet c (H x) (D x) 0 i.succ j.succ
      rw [rawMetricCauchyJet_time]
      simp only [Matrix.of_apply,Fin.cases_succ,J,Gauge.matrixD_apply]
      have he : 1 + (H x).lapseCorrection = lapseOf (Z.1 p) := by
        change 1 + (lapseOf (Z.1 p) - 1) = _
        ring
      change Kslice Z.1 p i j =
        canonicalSecondForm c.gamma (H x).metric (D x).momentum i j at hEntry
      rw [he, ← hEntry]
      change _ = 2 * lapseOf (Z.1 p) * Kslice Z.1 p i j + metricLieOfRates (H x) (D x) i j
      unfold Kslice
      simp only [Matrix.of_apply]
      change _ = 2 * lapseOf (Z.1 p) * (_ / (2 * lapseOf (Z.1 p))) + _
      have hN₂ : 2 * lapseOf (Z.1 p) ≠ 0 := mul_ne_zero (by norm_num) hN.ne'
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hN₂]
      simp only [metricLieOfRates, Matrix.of_apply,H,D,offerDensityValues,offerDensityRates]
      change _ = _ - _ + _
      exact (sub_add_cancel _ _).symm
    have hJ k : (J k).IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      have he : (fun q => Z.1 q j i) =ᶠ[𝓝 p] fun q => Z.1 q i j :=
        (hSym x).mono fun q hq => hq.apply i j
      simp only [J,Gauge.matrixD_apply,d4,he.fderiv_eq (𝕜 := ℝ)]
    have hF k : (F k).IsSymm := by
      cases k using Fin.cases with
      | zero =>
        apply Matrix.IsSymm.ext
        intro i j
        refine Fin.cases (fun j => Fin.cases ?_ (fun j => ?_) j)
          (fun i j => Fin.cases ?_ (fun j => ?_) j) i j
        · rfl
        · simp [F,rawMetricCauchyJet_time]
        · simp [F,rawMetricCauchyJet_time]
        · rw [← hTime i j, ← hTime j i]
          exact (hJ 0).apply i.succ j.succ
      | succ k => rw [← hSpace k]; exact hJ k.succ
    have hMargin : (H x).metric.PosDef ∧ 0 < 1 + (H x).lapseCorrection := by
      exact ⟨hPos,by simpa [H,offerDensityValues] using hN⟩
    have hDet : (Z.1 p).det ≠ 0 := by
      change (Z.1 (t,x)).det ≠ 0
      rw [hAssemble,densityCauchyMetric,ADM.det_assemble _ _ _
        (isHermitian_iff_isSymm.mp hMargin.1.1)]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hMargin.2.ne')) hMargin.1.det_pos.ne'
    have hA₀ : A 0 0 ≠ 0 := by
      change (Z.1 (t,x))⁻¹ 0 0 ≠ 0
      rw [hAssemble,densityCauchyMetric,inverse_assemble_time_time _ _ _ hMargin.1 hMargin.2]
      exact div_ne_zero (by norm_num) (pow_ne_zero _ hMargin.2.ne')
    have hSame : (Z.1 p).IsSymm := (hSym x).self_of_nhds
    have hAS : A.IsSymm := hSame.inv
    have hSource (i : Index) :
        cauchyHarmonicSource (Z.1 p)⁻¹ (fun k => Gauge.matrixD Z.1 k p) i = 0 := by
      change Gauge.harmonicSource Z.1 i p = 0
      rw [Gauge.harmonicSource_eq_lowered (isUnit_iff_ne_zero.mpr hDet) (hSym x)]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hGauge x k)
    have hEq := harmonicCauchy_source_linear_unique hAS hA₀ hJ
      (harmonicCauchyJet_symm A F hF)
      (fun i => (hSpace i).trans (harmonicCauchyJet_spatial A F i).symm)
      (fun i j => (hTime i j).trans (harmonicCauchyJet_spatialVelocity A F i j).symm)
      hSource
      (harmonicCauchyJet_source_zero A hAS hA₀ F)
    change J k = densityCauchyMetricJet c (H x) (D x) k
    rw [densityCauchyMetricJet, ← hAssemble]
    exact congrFun hEq k
  · intro x k
    refine Fin.cases ?_ (fun i => rfl) k
    simp only [densityCauchyScalarJet,Fin.cases_zero,offerDensityValues,offerDensityRates]
    have hN := (hADM x).2.1
    have hRoot := Real.sqrt_pos.mpr (hADM x).1.det_pos
    rw [show 1 + (lapseOf (Z.1 (t,x)) - 1) = lapseOf (Z.1 (t,x)) by ring]
    unfold scalarPi
    field_simp [hN.ne',hRoot.ne']
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
