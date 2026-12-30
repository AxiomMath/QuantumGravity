import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalVelocityChart
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestVelocitySupport

/-! The annular fit on the literal laboratory chart and its common measured inverse. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

open private labRestSections tripleLabUnitary
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)
  (high : ℝ) (W : AnnularProfile) (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C)
  (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ high)

/-- The bounded annular injection with the chart from the physical three-particle sector. -/
def physicalAnnularInjection : Injection x massFloor high :=
  injectionOfChart (physicalVelocityChart x ϑ hFloor) high W C hC starts

/-- Its original three-particle coefficient is the inverse laboratory image
of the spectral section in the common mass–velocity measure. -/
theorem physicalAnnularInjection_commonInverse (v : x.H.E) :
    tripleMassSections x ϑ hFloor
        (massCutInput x massFloor ((physicalAnnularInjection x ϑ hFloor high W C hC starts).map v)) =
      tripleLabUnitary.symm (annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor)
        (((massCutInput x massFloor).compLpL 2 velocityMeasure)
          (spectralSection x massFloor high W C hC starts v))) := by
  let J := physicalAnnularInjection x ϑ hFloor high W C hC starts
  let f := spectralSection x massFloor high W C hC starts v
  let q := ((massCutInput x massFloor).compLpL 2 velocityMeasure) f
  apply tripleLabUnitary.injective
  rw [tripleLabUnitary.apply_symm_apply]
  change labRestSections x ϑ hFloor (J.map v) =
    annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q
  have hchart : physicalVelocityChartMap x ϑ hFloor (J.map v) = f :=
    chart_value (physicalVelocityChart x ϑ hFloor) high W C hC starts v
  have hencode := ae_physicalVelocityChartMap_encode x ϑ hFloor (J.map v)
  rw [hchart] at hencode
  apply Lp.ext
  filter_upwards [hencode, ae_annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q,
    (massCutInput x massFloor).coeFn_compLpL f] with u hu hq hf
  rw [hq, hf]
  exact hu.symm

end QG.Scalar.Scattering.AnnularFrame
