import QG.Scalar.Fields.Transfers.MovingDistinguishedInstalledRow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

/-! The literal upper-mass subtraction inside the physical ordered wait. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private distinguished_original_energyCut from QG.Scalar.Fields.Transfers.MovingDistinguishedInstalledRow

variable {c : Constants} (x : Realized c) (i : ℕ) (σ : ℝ) {cut : Space3 → ℝ}
    (hcut : Measurable cut) {f g : ℝ → ℝ}

/-- Only the upper distinguished energy enters this measured gate.
The scale is the original dyad and every occupation is included. -/
def movingOrderedWaitMassGate (f g : ℝ → ℝ) : Op x.H :=
  movingMassGate (fockCoordinates x.F) c.hbar (scale i) σ cut hcut f g

variable (hf : Measurable f) (hg : Measurable g) {M : ℝ}
  (hM : ∀ t, |f t| ≤ M) (hG : ∀ t, g t ∈ Icc (0 : ℝ) 1)

include hf hg hM hG

/-- The same gate commutes with the original joint-charge projections
and with the original free motion, including off the dyad. -/
theorem movingOrderedWaitMassGate_conserves :
    (∀ V : Set Four, MeasurableSet V → Commute (movingOrderedWaitMassGate x i σ hcut f g)
      (x.F.charge.P V)) ∧
    ∀ t : ℝ, Commute (movingOrderedWaitMassGate x i σ hcut f g) (x.F.free t : Op x.H) := by
  let S := fockCoordinates x.F
  let D := movingOrderedWaitMassGate x i σ hcut f g
  have hD (n : ℕ) (v : x.H.E) := movingMassGate_wave S c.hbar (scale i) σ hcut hf hg hM hG n v
  constructor
  · intro V hV
    apply ContinuousLinearMap.ext
    intro v
    change D (x.F.charge.P V v) = x.F.charge.P V (D v)
    apply S.ext
    intro n
    filter_upwards [hD n (x.F.charge.P V v), hD n v, x.F.particles V hV n v,
      x.F.particles V hV n (D v)] with k h₁ h₂ h₃ h₄
    change x.F.wave n (D (x.F.charge.P V v)) k = x.F.wave n (x.F.charge.P V (D v)) k
    change x.F.wave n (D (x.F.charge.P V v)) k = _ at h₁
    change x.F.wave n (D v) k = _ at h₂
    simp only [S, fockCoordinates] at h₁ h₂
    rw [h₁,h₃,h₄,h₂]
    split_ifs <;> simp
  · intro t
    apply ContinuousLinearMap.ext
    intro v
    change D (x.F.free t v) = x.F.free t (D v)
    apply S.ext
    intro n
    filter_upwards [hD n (x.F.free t v), hD n v, fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
      fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (D v)] with k h₁ h₂ h₃ h₄
    change x.F.wave n (D (x.F.free t v)) k = x.F.wave n (x.F.free t (D v)) k
    change x.F.wave n (D (x.F.free t v)) k = _ at h₁
    change x.F.wave n (D v) k = _ at h₂
    change x.F.wave n (x.F.free t v) k = _ at h₃
    change x.F.wave n (x.F.free t (D v)) k = _ at h₄
    simp only [S, fockCoordinates] at h₁ h₂
    rw [h₁,h₃,h₄,h₂,smul_smul,smul_smul,mul_comm]

/-- Its support is the original physical dyad, with room for the upper
mass subtraction inside the chosen collar. The transfer width of the
gate itself is zero. -/
theorem movingOrderedWaitMassGate_spec (hσ : 0 < σ) {a α β : ℝ}
    (hf' : ∀ t, f t ≠ 0 → t ∈ Ioo α β) (hg' : ∀ t ≥ 2, g t = 0)
    (hShell : Ioo (scale i*α) (scale i*(β+2*σ)) ⊆ trialShell (c.mass*a) i) :
    let D := movingOrderedWaitMassGate x i σ hcut f g
    let P := trialSoftEnergyProjection x a i
    IsSelfAdjoint D ∧ ‖D‖ ≤ M ∧ P*D = D ∧ D*P = D ∧ TrialTransferUp x.F.energy D 0 := by
  intro D P
  have hSupp := movingMassGate_energy_support (fockCoordinates x.F) c.quantum.le
    (by unfold scale; positivity : 0 < scale i) hσ hcut hf hg hM hG hf' hg' measurableSet_Icc hShell
  rw [distinguished_original_energyCut x.F measurableSet_Icc] at hSupp
  refine ⟨movingMassGate_selfAdjoint _ _ _ _ hcut hf hg hM hG,
    movingMassGate_norm _ _ _ _ hcut hf hg hM hG, hSupp.1,hSupp.2,?_⟩
  apply TrialTransferUp.of_commutes
  intro b
  rw [x.F.totalEnergy _ measurableSet_Iic]
  exact (movingOrderedWaitMassGate_conserves x i σ hcut hf hg hM hG).1 _
    (measurable_fst measurableSet_Iic)

end QG.Scalar.Fields
