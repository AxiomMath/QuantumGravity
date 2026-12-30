import QG.Scalar.Integration.Calibration.RegisteredCalibrationOrbit
import QG.Scalar.Integration.Calibration.RegisteredCalibrationThreshold
import QG.Scalar.Integration.Placement.RegisteredCutGrowth
import QG.Scalar.Fields.Returns.Sharp.SharpReturnPrincipalOrders

/-! The particle comparison with arbitrary positive order slack.
Both signs at inverse Planck time use the selected Einstein table
itself. This price precedes the same-order commutator estimate. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredCalibration

open ScalarModel Canonical.RadialDelay Scattering Scattering.ParticleCalibration
open Boson Fields QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    (P : Calibration c W start D first F)

theorem colour_growth (i : ℕ) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    CutGrowth (base c).F.energy (unitaryOp ((P.colour i).run t)) (1+δ) := by
  obtain ⟨C, hC, limit⟩ := exists_subpower hδ
  refine ⟨C+1, by linarith, ?_⟩
  intro b hb v hv
  have h : 0 ≤ b-1 := sub_nonneg.mpr hb
  obtain ⟨m, _, hm, price⟩ := limit (b-1) h
  rw [show 1+(b-1) = b by ring] at price
  have hp : 1 ≤ b ^ (1+δ) := Real.one_le_rpow hb (by positivity)
  exact boundedEnergy_mono (price.trans (by linarith only [hp])) (orbit P i h hm t hv)

/-- The exponent and constant precede the graph vector and its
entire unrestricted spectral tail. -/
theorem colour_smallLoss (i : ℕ) (t : ℝ) :
    SmallGraphLoss (base c).F.energy ((P.colour i).run t) := by
  intro p hp ε hε
  let δ := ε / (1+p)
  have hδ : 0 < δ := by unfold δ; positivity
  have loss : (1+δ)*p ≤ p+ε := by
    have h : δ * (1+p) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hE : (base c).F.energy.nonnegative := (elementaryBoundary c).free.positive
  obtain ⟨C, hC, h⟩ := (colour_growth P i t hδ).power hE (by positivity) hp
  refine ⟨C, hC, fun v z hz => ?_⟩
  obtain ⟨y, hy, hyb⟩ := powerMono hE loss hz
  obtain ⟨u, hu, hub⟩ := h v (mem_univ _) y hy
  exact ⟨u, hu, hub.trans (mul_le_mul_of_nonneg_left hyb hC)⟩

theorem smallLoss :
    SmallGraphLoss (base c).F.energy P.particle.map ∧
      SmallGraphLoss (base c).F.energy P.particle.map.symm := by
  let U : Unitary (base c).H (base c).H := P.particle.map
  have hU : U = ((P.colour 0).run c.hbar⁻¹).trans ((P.colour 1).run c.hbar⁻¹) := P.particle_eq
  change SmallGraphLoss (base c).F.energy U ∧ SmallGraphLoss (base c).F.energy U.symm
  rw [hU, LinearIsometryEquiv.symm_trans, (P.colour 1).symm, (P.colour 0).symm]
  exact ⟨(colour_smallLoss P 0 _).trans (colour_smallLoss P 1 _),
    (colour_smallLoss P 1 _).trans (colour_smallLoss P 0 _)⟩

end QG.Scalar.Integration.RegisteredCalibration
