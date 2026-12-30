import QG.Scalar.Integration.Emission.RegisteredAdmittedFraction
import QG.Scalar.Integration.Emission.RegisteredPolygonSlots
import QG.Scalar.Integration.Placement.RegisteredReserveSupports
import QG.Scalar.Laboratory.Communication.Controllers.SpareExtensionGuard

/-! The laboratory exchange fixes the original marked polygon generators. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Boson
open Canonical.BodyPlacement (Supported)
open Canonical.RadialDelay (UpperMesh)
open Scattering.RadialRegistration (base)
open QG.Scalar.Measurements.Laboratory (ElementaryPlan Bins JointPrice)
open RegisteredPrincipalVacancies (soft_support_exclusions)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves)
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- One late floor suffices for every marked copy depth and laboratory exchange. -/
theorem eventually_markedLab (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {IZ : Iso completedHilbert completedHilbert}
      (D : RawCopies (base c) IZ C₀ N) {P₁ P₂ : ℕ → JointPrice}
      (lab : ElementaryPlan c P₁ P₂) {mesh : UpperMesh}
      (G : ∀ j, lab.start ≤ j → Bins mesh j), ∀ d i u, u ∈ D.waves d i → lab.motion G u = u := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hPrice := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp hr).eventually_ge_atTop C₀
  obtain ⟨first, ready⟩ := eventually_atTop.mp
    ((eventually_placed_zero QG.Scalar.Binding.radiusCalibration (ε := 1/40) (by norm_num)).and hPrice)
  filter_upwards [eventually_ge_atTop first] with N hN
  intro c IZ D P₁ P₂ lab mesh G d i u hu
  have exclusions (v : (base c).H.E) (hv : v ∈ D.waves d i) :
      legProjection (base c) (1/40) v = 0 ∧ NoScalarVacancyWaves (base c) v := by
    obtain ⟨hi, _, _, _, _, _, _, _, _, _, _, hs, hmass, _, hC, hτ, hF, hPlaced⟩ :=
      D.tuples d i v hv
    obtain ⟨hard, price⟩ := ready i (hN.trans hi)
    have hz := hard hs hmass (hC.trans (max_le price le_rfl)) hτ hF hPlaced
    have soft : Supported (base c) v (fun _ k _ =>
        ∀ j, frequency c (k j) < (1/40) * Body.energy c k) := by
      intro n
      have hWave := legProjection_wave (base c) (1/40) n v
      rw [hz] at hWave
      have hZero : (base c).F.wave n 0 =ᵐ[volume] 0 :=
        Fields.wave_zero (formSectors (base c)) n
      filter_upwards [hWave, hZero] with k hk hZero σ hσ j
      apply not_le.mp
      intro hLeg
      rw [ite_eq_left (show k ∈ legEvent c (1/40) n from ⟨j, hLeg⟩), hZero] at hk
      exact hσ ((congrFun hk σ).symm)
    exact soft_support_exclusions soft
  exact lab.motion_spare_span G (D.waves d i)
    (fun v hv => Or.inr (Or.inl (exclusions v hv).1))
    (fun v hv => Or.inl (exclusions v hv).2)
    u (subset_closure (Submodule.subset_span hu))

end QG.Scalar.Integration.RegisteredEmission
