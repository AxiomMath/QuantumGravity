import QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Integration.Propagation.RegisteredAdditivePower
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

/-! Free energy graph estimates for the linear and additive readings. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private additive_linear_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert}

/-- An ordinary reading with weight dominated by free energy costs half
an energy order at the incident ball radius. -/
theorem high_read_ball (S : Sectors H) (c : Constants) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {κ : ℝ}, 0 ≤ κ →
      ∀ {w : Space3 → ℝ}, Measurable w → (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • (Complex.I • weightAmp w f))) →
      let E := (S.fock c.hbar).energy
      ∀ {R D : ℝ}, 1 ≤ R → ∀ {v z : H.E}, ‖v‖ ≤ D →
        E.graphBound ((m+1 : ℕ) : ℝ) v (2 * D * R^(m+1)) → ScalarModel.Graph X.operator v z →
        E.graphBound m z (C * κ * normAmp (weightAmp (labelWeight (m+2)) f) *
          D * R^m * Real.sqrt R) := by
  obtain ⟨A, hA, hLift⟩ := response_ordinary_half_energy_lift (c := c) S m
  refine ⟨4 * A * c.hbar, by positivity [c.quantum], ?_⟩
  intro κ hκ w hw hW f hf hfW X hX E R D hR v z hv hTop hz
  have hD := (norm_nonneg v).trans hv
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hfω := selectedReceiver_freeLabel (c := c) hf (hfW 1)
  have hg : Amplitude (Complex.I • weightAmp w f) :=
    amplitude_smul _ (moving_amplitude_energy_domination hw hκ hW hf hfω).1
  obtain ⟨hgW, hgN⟩ := additive_linear_budget hw hκ hW hf (Nat.le_succ (m+1)) (hfW (m+2))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp : 0 ≤ (m : ℝ) + halfOrder := by rw [halfOrder]; positivity
  have hpTop : (m : ℝ) + halfOrder ≤ ((m+1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ, halfOrder]
    linarith
  have hv₂ : ‖v‖ ≤ 2 * D := hv.trans (by linarith)
  obtain ⟨u, hu, huN⟩ := softBall_intermediate E hE hR hv₂ hTop hp hpTop
  obtain ⟨y, hy, q, hq, hqN⟩ := hLift m hm le_rfl hg hgW hX hu
  refine ⟨q, graphUnique hy hz ▸ hq, hqN.trans ?_⟩
  calc
    _ ≤ (A * ((κ * c.hbar) * normAmp (weightAmp (labelWeight (m+2)) f))) *
        (2 * (2 * D) * R^((m : ℝ) + halfOrder)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgN hA.le) huN (norm_nonneg _)
        (mul_nonneg hA.le (mul_nonneg (mul_nonneg hκ c.quantum.le) (Real.sqrt_nonneg _)))
    _ = _ := by
      rw [Real.rpow_add hRpos, Real.rpow_natCast, halfOrder, ← Real.sqrt_eq_rpow]
      ring

/-- The additive reading costs one incident order with the same domination
constant as its one-particle weight. -/
theorem high_read_ball_additive (S : Sectors H) (c : Constants) (m : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : Space3 → ℝ} (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    let E := (S.fock c.hbar).energy
    ∀ {R D : ℝ} {v z : H.E}, E.graphBound ((m+1 : ℕ) : ℝ) v (2 * D * R^(m+1)) →
      ScalarModel.Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v z →
      E.graphBound m z (2 * κ * D * R^m * R) := by
  intro E R D v z hTop hz
  obtain ⟨u, hu, huN⟩ := hTop
  have hu' : ScalarModel.Graph (E.power ((m : ℝ) + 1)) v u := by
    simpa only [Nat.cast_succ] using hu
  obtain ⟨y, hy, q, hq, hqN⟩ := moving_additive_energy_graph S c.quantum hw hκ hW m hu'
  refine ⟨q, graphUnique hy hz ▸ hq, hqN.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left huN hκ).trans_eq (by rw [pow_succ]; ring)

end QG.Scalar.Fields
