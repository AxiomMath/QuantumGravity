import QG.Scalar.Fields.Flight.Instruments.FlightPulseDrift
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit

/-! Reached-column comparison and its pulse-weighted drift bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson
open QG.Scalar.Measurements.Stations
open QG.Scalar.Scattering (tendsto_apply_of_uniform_bound)
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false

theorem flight_work_column {Y : Hilbert} (U V : Unitary Y Y)
    (A B : Op Y) (v : Y.E) {ε δ M : ℝ}
    (hA : ‖A‖ ≤ M) (h₁ : ‖U v - V v‖ ≤ ε)
    (h₂ : ‖A (V v) - B (V v)‖ ≤ δ)
    (h₃ : ‖U (pullOp V B v) - V (pullOp V B v)‖ ≤ ε) :
    ‖pullOp U A v - pullOp V B v‖ ≤ M*ε + δ + ε := by
  have hFirst : ‖A (U v) - A (V v)‖ ≤ M * ε := by
    rw [← map_sub]
    exact (A.le_of_opNorm_le hA _).trans
      (mul_le_mul_of_nonneg_left h₁ ((norm_nonneg A).trans hA))
  have hPull : ∀ (W : Unitary Y Y) (T : Op Y), W (pullOp W T v) = T (W v) := by
    intro W T
    exact W.apply_symm_apply (T (W v))
  have hLast : ‖B (V v) - U (pullOp V B v)‖ ≤ ε := by
    rw [← hPull V B, norm_sub_rev]
    exact h₃
  rw [← U.norm_map, map_sub, hPull U A]
  calc
    _ ≤ ‖A (U v) - B (V v)‖ + ‖B (V v) - U (pullOp V B v)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖A (U v) - A (V v)‖ + ‖A (V v) - B (V v)‖) +
        ‖B (V v) - U (pullOp V B v)‖ :=
      add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl
    _ ≤ M * ε + δ + ε := add_le_add (add_le_add hFirst h₂) hLast

theorem flight_work_drift {Y : Hilbert} {ι : Type} [Fintype ι]
    {h : ℝ → ℝ} {σ B ε a b : ℝ}
    (hp : pulse h σ) (hb : StationPulseBounds h σ B) (hab : a ≤ b) (hε : 0 ≤ ε)
    (t : ι → ℝ) (enabled : ι → Prop) (U V : ℝ → Unitary Y Y)
    (X Z : ι → ℝ → Op Y) (v : Y.E)
    (hu : ∀ u, ContinuousOn (fun s => U s u) (Icc a b))
    (hv : ∀ u, ContinuousOn (fun s => V s u) (Icc a b))
    (hx : ∀ i, enabled i → (∀ s, ‖X i s‖ ≤ 1) ∧
      ∀ u, ContinuousOn (fun s => X i s u) (Icc a b))
    (hz : ∀ i, enabled i → (∀ s, ‖Z i s‖ ≤ 1) ∧
      ∀ u, ContinuousOn (fun s => Z i s u) (Icc a b))
    (hd : ∀ i, enabled i → ∀ s ∈ Icc a b, s-t i ∈ tsupport h →
      ‖U s v - V s v‖ ≤ ε ∧ ‖X i s (V s v) - Z i s (V s v)‖ ≤ ε ∧
      let y := pullOp (V s) (Z i s) v
      ‖U s y - V s y‖ ≤ ε) :
    ‖flightPulseDrift (Y := Y) h t enabled a b (fun i s => pullOp (U s) (X i s) v) -
      flightPulseDrift (Y := Y) h t enabled a b (fun i s => pullOp (V s) (Z i s) v)‖ ≤
      (Fintype.card ι : ℝ) * (2 * (B/σ) * (3 * ε)) := by
  have hDeriv : Continuous (deriv h) := ((hp.2.1 2).deriv' (n := 1)).continuous
  have hIntegral (i : ι) (W : ℝ → Unitary Y Y) (A : ℝ → Op Y)
      (hW : ∀ u, ContinuousOn (fun s => W s u) (Icc a b))
      (hA : (∀ s, ‖A s‖ ≤ 1) ∧ ∀ u, ContinuousOn (fun s => A s u) (Icc a b)) :
      IntervalIntegrable (fun s => deriv h (s-t i) • pullOp (W s) (A s) v) volume a b := by
    have hPulled : ContinuousOn (fun s => pullOp (W s) (A s) v) (Icc a b) := by
      intro s hs
      have hForward (u : Y.E) : Tendsto (fun r => W r u) (𝓝[Icc a b] s) (𝓝 (W s u)) :=
        (hW u s hs).tendsto
      have hReached : Tendsto (fun r => A r (W r v)) (𝓝[Icc a b] s) (𝓝 (A s (W s v))) :=
        tendsto_apply_of_uniform_bound hA.1 (hForward v) (hA.2 (W s v) s hs).tendsto
      exact unitary_tendsto_apply (tendsto_unitary_symm_apply hForward) hReached
    have hShift : Continuous (fun s => deriv h (s-t i)) :=
      hDeriv.comp (continuous_id.sub continuous_const)
    exact (hShift.continuousOn.smul hPulled).intervalIntegrable_of_Icc hab
  refine flight_pulse_drift (Y := Y) hp hb hab (mul_nonneg (by norm_num) hε) t enabled
    (fun i s => pullOp (U s) (X i s) v) (fun i s => pullOp (V s) (Z i s) v)
    (fun i hi => hIntegral i U (X i) hu (hx i hi))
    (fun i hi => hIntegral i V (Z i) hv (hz i hi)) ?_
  intro i hi s hs hActive
  obtain ⟨hForward, hColumn, hReturn⟩ := hd i hi s hs hActive
  calc
    _ ≤ 1 * ε + ε + ε :=
      flight_work_column (U s) (V s) (X i s) (Z i s) v ((hx i hi).1 s)
        hForward hColumn hReturn
    _ = 3 * ε := by ring

end QG.Scalar.Fields
