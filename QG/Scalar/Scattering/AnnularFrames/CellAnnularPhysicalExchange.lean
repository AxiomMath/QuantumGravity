import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalInjection

/-! The physical annular section on the source-to-active leg of the cell exchange. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

open private tripleLabUnitary from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
  (F : Data x M X) (ϑ : Cutoff) (hFloor : 0 < F.massFloor) (W : AnnularProfile)
  (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C) (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ F.high)

local notation "Jphys" => physicalAnnularInjection x ϑ hFloor F.high W C hC starts

/-- Identify the installed injection on exactly the source projection used in the swap. -/
theorem physicalAnnularExchange_apply
    (hInjection : F.Jw * F.Qa = (Jphys).map * F.Qa) (v : x.H.E) :
    F.swap (F.Qa v) = (Jphys).map (F.Qa v) :=
  (F.swap_source v).trans (DFunLike.congr_fun hInjection v)

/-- On the source range, the physical swap is the common measured inverse
of the annular spectral section. -/
theorem physicalAnnularExchange_commonInverse
    (hInjection : F.Jw * F.Qa = (Jphys).map * F.Qa) (v : x.H.E) :
    tripleMassSections x ϑ hFloor (massCutInput x F.massFloor (F.swap (F.Qa v))) =
      tripleLabUnitary.symm (annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor)
        (((massCutInput x F.massFloor).compLpL 2 velocityMeasure)
          (spectralSection x F.massFloor F.high W C hC starts (F.Qa v)))) := by
  rw [physicalAnnularExchange_apply F ϑ hFloor W C hC starts hInjection]
  exact physicalAnnularInjection_commonInverse x ϑ hFloor F.high W C hC starts (F.Qa v)

/-- The exchanged physical section lies in the matched rest ball on the charge cone. -/
theorem ae_physicalAnnularExchange_rest_ball
    (hInjection : F.Jw * F.Qa = (Jphys).map * F.Qa) (n : ℕ) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      ‖(massAt ϑ z.1 • velocityFour z.2.1).2‖ <
        (massAt ϑ z.1 • velocityFour z.2.1).1 / 10 →
      2 ≤ ‖velocityToRest z.2.1 u‖ →
      (fockVelocityRest x ϑ n ((physicalVelocityChart x ϑ hFloor).chart (F.swap (F.Qa v)) u)).val z = 0 := by
  rw [physicalAnnularExchange_apply F ϑ hFloor W C hC starts hInjection]
  exact ae_injection_chart_rest_ball (physicalVelocityChart x ϑ hFloor)
    F.high W C hC starts ϑ n (F.Qa v)

end QG.Scalar.Scattering.AnnularFrame
