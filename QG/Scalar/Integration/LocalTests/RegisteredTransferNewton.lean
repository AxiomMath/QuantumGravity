import QG.Scalar.Integration.LocalTests.RegisteredTransferGraph
import QG.Scalar.Integration.LocalTests.RegisteredTransferEdge
import QG.Scalar.Fields.Newton.Profiles.NewtonColourInterior

/-! Strict energy transfer on the two physical clips used by the
Newton colour commutator. Choose the distance after the width. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Scattering Fields
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries (nearBand_measurable)
open Canonical.RadialDelay (Bump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Each active leg in the test costs at least m B⁻³. There is no
energy lower bound on other legs and no cutoff on their count. -/
theorem nearbyLift_transfer (c : Constants) (g : Bump) (j : ℕ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop,
      NewtonPositionTransfer c j (nearbyLift c (nearBand_measurable c j) g D) w := by
  obtain ⟨m, edge⟩ := nearLift_edge c g j
  filter_upwards [nearbyMultiplier_energy c g m hw] with D hD
  have spread (p : ℕ) (hp : p ≤ m) (q : ℕ) :
      EnergySpread c w (nearbyMultiplier c g D (trialAnnularPattern p q)) :=
    hD (p + q) _ (by rwa [card_trialAnnularPattern])
  intro s t hs ht hSep
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q := E.P (Icc 0 (64 * (c.mass * r j)))
  have hQ : Q.adjoint = Q := (E.symm _ measurableSet_Icc).adjoint_eq
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, E.P s (Q (nearbyLift c (nearBand_measurable c j) g D (Q (E.P t v))))⟫_ℂ =
    ⟪u,0⟫_ℂ
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
    (E.symm s hs).adjoint_eq, ← ContinuousLinearMap.adjoint_inner_left,
    hQ]
  exact edge D w spread hs ht hSep u v

end QG.Scalar.Integration.RegisteredNearby
