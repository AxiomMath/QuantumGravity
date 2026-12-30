import QG.Scalar.Fields.Transfers.MovingCoherentGateGraph
import QG.Scalar.Fields.Transfers.MovingCoherentWeightedTaylor
import QG.Scalar.Fields.Transfers.MovingDyadicGate
import QG.Scalar.Fields.Transfers.MovingEnergyDilation

/-! Energy graph prices of the physical scheduled window at the normalized
dyadic scale, with the same free multiplier on both sides of the dilation. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private chi_borel from QG.Scalar.Fields.Transfers.FittedCore
open private r_pos from QG.Scalar.Fields.Occupation.NumberRow

private theorem moving_scheduled_window_pullback {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (s : Schedule)
    {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hχ : s.χ j = fun t => χ (t / r j)) (w : x.H.E) :
    let V := x.F.scaling L
    let β := L / (c.mass * r j)
    V.symm (freeWindow x (s.χ j) (V w)) =
      (S.fock c.hbar).energy.bounded (fun t => (χ (β * (L⁻¹^2 * t)) : ℂ)) w := by
  dsimp only
  have hg := moving_free_energy_gate_dilation c S hL (chi_borel c s j) w
  unfold freeWindow
  rw [hF]
  dsimp only at hg
  change (S.scaling L).symm
    ((S.fock c.hbar).energy.bounded (fun t => (s.χ j (t / c.mass) : ℂ)) (S.scaling L w)) = _
  rw [hg, LinearIsometryEquiv.symm_apply_apply]
  have hEq : (fun t : ℝ => (s.χ j (t / L / c.mass) : ℂ)) =
      fun t => (χ ((L / (c.mass * r j)) * (L⁻¹^2 * t)) : ℂ) := by
    funext t
    rw [hχ]
    congr 2
    field_simp [hL.ne', (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)).ne', (r_pos j).ne']
  rw [hEq]

/-- For any dyad with the common normalized gate, the literal laboratory
window preserves each shifted energy graph and its quadratic Taylor error
loses three input orders. The same constants work at every such dyad and
physical scale. -/
theorem moving_scheduled_normalized_gate_graph {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (s : Schedule)
    (m : ℕ) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (c.hbar * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ) :
    ∃ P C : ℝ, 0 ≤ P ∧ 0 ≤ C ∧
      ∀ L ≥ (1 : ℝ), ∀ j, (s.χ j = fun t => χ (t / r j)) →
      ∀ {v z : x.H.E},
        let E := (S.fock c.hbar).energy
        let V := x.F.scaling L
        let D := S.displacement (L • f)
        let β := L / (c.mass * r j)
        let a := β * (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
        let d (t : ℝ) := ((β * (L⁻¹^2 * t) - a : ℝ) : ℂ)
        let w := D.symm (V.symm (freeWindow x (s.χ j) (V (D v))))
        (Graph (E.power m) v z → E.graphBound m w (P * (1 + |β|)^(2*m) * ‖z‖)) ∧
        (Graph (E.power ((m : ℝ)+3)) v z →
          ∃ u₁ u₂, Graph (E.mult d) (D v) (D u₁) ∧
            Graph (E.mult (d^2)) (D v) (D u₂) ∧
            E.graphBound m (w - ((χ a : ℂ) • v +
              ((deriv χ a : ℝ) : ℂ) • u₁ +
              ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂))
              (C * (1 + |β|)^(2*m) * |β|^3 * L⁻¹^3 * ‖z‖)) := by
  have hχc : ContDiff ℝ ∞ (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hSuppc : HasCompactSupport (fun t => (χ t : ℂ)) :=
    hSupp.comp_left Complex.ofReal_zero
  obtain ⟨P, hP, hBound⟩ := moving_coherent_smooth_gate_graph S c.quantum m hf hχc hSuppc
  obtain ⟨C, hC, hTaylor⟩ := moving_coherent_weighted_taylor S c.quantum m hf hχ hSupp
  refine ⟨P, C, hP, hC, fun L hL j hj v z => ?_⟩
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hε : L⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hLp, inv_le_one_of_one_le₀ hL⟩
  let β := L / (c.mass * r j)
  dsimp only
  rw [moving_scheduled_window_pullback x S hF s hLp j hj (S.displacement (L • f) v)]
  constructor
  · intro hz
    simpa only [inv_inv] using hBound L⁻¹ hε β hz
  · intro hz
    simpa only [inv_inv] using hTaylor L⁻¹ hε β hz

/-- The same common gate profile is used in each active dyad of the
normalized schedule. This identifies the physical operator in the
preceding graph comparison on the constructed schedule. -/
theorem normalizedMassSchedule_active_gate (s : Schedule) {j : ℕ} (hj : s.floor ≤ j) :
    (normalizedMassSchedule s).χ j = fun t => normalizedScheduleGate (t / r j) := by
  funext t
  exact ite_eq_left hj

end QG.Scalar.Fields
