import QG.Scalar.Dynamics.Radiation.Profiles.BroadIncidentCount
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadOmitted

/-! Restoration of the omitted lower shells on the incident column.
The operator estimate holds before and after removing the count projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

theorem BroadInputs.omitted {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ j, r j^(2/3:ℝ) ≤ L n^(102/100:ℝ) → ∀ b k,
      let u := completedSectors.scaling (L n) (v n)
      ‖Y.A false b k 0 u - Y.A false b k j u‖ ≤ L n^(-96/100:ℝ)*R n^(3/2:ℝ)*D n := by
  filter_upwards [BroadInputs.incidentCount Y hL h] with n cutoff
  intro j hj b k u
  obtain ⟨I,hI,hEq⟩ := broad_omitted_window Y b j
  have hCut := ((Y.unmasked b 0).strong k u).sub ((Y.unmasked b j).strong k u)
  apply le_of_tendsto' hCut.norm
  intro e
  let Q : Op completedHilbert := (base c).F.energy.P (Iic (e:ℝ))
  change ‖(Q * Y.A false b k 0 * Q - Q * Y.A false b k j * Q) u‖ ≤ _
  have hEq' := hEq (Nat.cast_nonneg e) k
  dsimp only at hEq'
  unfold Q
  rw [hEq']
  exact cutoff k (Nat.cast_nonneg e) j false I (fun i hi => (hI i hi).le.trans hj)

theorem BroadInputs.omittedLimit {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ j, r j^(2/3:ℝ) ≤ L n^(102/100:ℝ) → ∀ b,
      let u := completedSectors.scaling (L n) (v n)
      ∀ {w z : completedHilbert.E},
        Tendsto (fun k => Y.A false b k 0 u) atTop (𝓝 w) →
        Tendsto (fun k => Y.A false b k j u) atTop (𝓝 z) →
        ‖w - z‖ ≤ L n^(-96/100:ℝ)*R n^(3/2:ℝ)*D n := by
  filter_upwards [BroadInputs.omitted Y hL h] with n hcut
  intro j hj b u w z hw hz
  exact le_of_tendsto' (hw.sub hz).norm (hcut j hj b)

end QG.Scalar.Dynamics.Radiation
