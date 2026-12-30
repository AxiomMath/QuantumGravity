import QG.Scalar.Fields.Newton.Cubic.NewtonArcDriftSub
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSupport

/-! Lipschitz control of the actual finite Newton arc speed. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At a fixed meeting, the sum of the active shell drifts is Lipschitz
on the order-`n` weighted ball in that same norm. -/
theorem newton_arc_speed_sub {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D) (n j : ℕ)
    (s : Finset ℕ) {L : ℝ} (hL : 1 ≤ L) {z : Bool}
    (hs : ∀ i ∈ s, newtonProfileRegion w z L i) :
    ∃ K ≥ (0 : ℝ), ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
      let price (a : Amp) := normAmp (weightAmp (labelWeight n) a)
      price f ≤ D → price g ≤ D →
      price (newtonCubicSpeed C w δ j s hL hf - newtonCubicSpeed C w δ j s hL hg) ≤
        K * price (f - g) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, ?_⟩
    intro f g hf hg _ _ price _ _
    have hZero : weightAmp (labelWeight n) (0 : Amp) = 0 := by
      funext k
      exact smul_zero _
    simp [newtonCubicSpeed, price, hZero, normAmp_zero]
  | @insert i s hi ih =>
    have hShell := hs i (Finset.mem_insert_self i s)
    have hTail (k : ℕ) (hk : k ∈ s) := hs k (Finset.mem_insert_of_mem hk)
    obtain ⟨K, hK, hBound⟩ := newton_arc_drift_sub C w hδ hD n j hL hShell
    obtain ⟨K', hK', hBound'⟩ := ih hTail
    obtain ⟨_, _, hSupport⟩ := newton_arc_support C w δ j s hL hTail
    refine ⟨K + K', add_nonneg hK hK', ?_⟩
    intro f g hf hg hfW hgW price hfD hgD
    have hInsert {a : Amp} (ha : Amplitude a) :
        newtonCubicSpeed C w δ j (insert i s) hL ha =
          newtonCubicDrift C w δ j i hL ha + newtonCubicSpeed C w δ j s hL ha := by
      unfold newtonCubicSpeed
      exact Finset.sum_insert hi
    have hShellW : Amplitude (weightAmp (labelWeight n)
        (newtonCubicDrift C w δ j i hL hf - newtonCubicDrift C w δ j i hL hg)) := by
      rw [weightAmp_sub]
      exact amplitude_sub ((newton_arc_drift_support C w δ j hL hShell hf hfW).2.1 n)
        ((newton_arc_drift_support C w δ j hL hShell hg hgW).2.1 n)
    have hTailW : Amplitude (weightAmp (labelWeight n)
        (newtonCubicSpeed C w δ j s hL hf - newtonCubicSpeed C w δ j s hL hg)) := by
      rw [weightAmp_sub]
      exact amplitude_sub ((hSupport hf hfW).2.1 n) ((hSupport hg hgW).2.1 n)
    rw [hInsert hf, hInsert hg, add_sub_add_comm]
    unfold price
    rw [weighted_amp_add, add_mul]
    exact (normAmp_add_bound hShellW hTailW).trans
      (add_le_add (hBound hf hg hfW hgW hfD hgD) (hBound' hf hg hfW hgW hfD hgD))

end QG.Scalar.Fields
