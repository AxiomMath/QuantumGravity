import QG.Scalar.Fields.Newton.Cubic.ShortArcMotion
import QG.Scalar.Fields.Newton.Activation.ShortNearRows
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Uniform label and order-two energy control on the signed arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newton_energy_label)
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
  {δ : ℝ} {j : ℝ → ℕ} {I : ℝ → Finset ℕ} {x : ℝ → Amp} {p : Amp} {f : ℝ → ℝ → Amp}

/-- At fixed label order the whole signed interval has an eventual
constant bound inherited from the initial labels and their displacement. -/
theorem short_arc_label_bounds (h : ShortLabels c p x)
    (hArc : ∀ᶠ L in atTop, ShortArc C w δ (j L) (I L) L (x L) (f L))
    (hMove : ∀ m, ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f L u - x L)) ≤ ε) (m : ℕ) :
    ∃ B : ℝ, ∀ᶠ L in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f L u)) ≤ B := by
  obtain ⟨B, hB⟩ := h.bounded m
  refine ⟨1 + B, ?_⟩
  filter_upwards [hArc, h.regular, hB, hMove m 1 one_pos] with L hF hX hBound hDist
  obtain ⟨_, _, _, hW, _⟩ := hF
  intro u hu
  have hw : Amplitude (weightAmp (labelWeight m) (f L u - x L)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hW u m) (hX.2.1 m)
  calc
    _ = normAmp (weightAmp (labelWeight m) (f L u - x L) +
        weightAmp (labelWeight m) (x L)) := by rw [← weighted_amp_add, sub_add_cancel]
    _ ≤ _ := (normAmp_add_bound hw (hX.2.1 m)).trans (add_le_add (hDist u hu) hBound)

/-- Strong convergence to the same centre is uniform on the closed arc.
In particular each fixed date has the original short label contract. -/
theorem short_arc_bounds (hp : X 2 p) (h : ShortLabels c p x)
    (hArc : ∀ᶠ L in atTop, ShortArc C w δ (j L) (I L) L (x L) (f L))
    (hMove : ∀ m, ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f L u - x L)) ≤ ε) :
    (∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      xNorm 2 (toEnergy c (f L u) - p) < ε) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, ShortLabels c p (fun L => f L u) := by
  have hClose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ L in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      xNorm 2 (toEnergy c (f L u) - p) < ε := by
    have hS := Real.sqrt_pos.mpr c.quantum
    filter_upwards [hArc, h.regular, h.close.eventually_lt_const (half_pos hε),
      hMove 3 (ε / 2 / Real.sqrt c.hbar) (div_pos (half_pos hε) hS)]
      with L hF hX hXClose hDiff
    obtain ⟨_, hf, _, hW, _⟩ := hF
    intro u hu
    have hw : Amplitude (weightAmp (labelWeight 3) (f L u - x L)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hW u 3) (hX.2.1 3)
    have hSub : toEnergy c (f L u - x L) = toEnergy c (f L u) - toEnergy c (x L) := by
      funext k
      exact smul_sub _ _ _
    obtain ⟨hDomain, hNorm⟩ := newton_energy_label c 2 (amplitude_sub (hf u) hX.1) hw
    rw [hSub] at hDomain hNorm
    have hStep : xNorm 2 (toEnergy c (f L u) - toEnergy c (x L)) ≤ ε / 2 :=
      hNorm.trans ((mul_le_mul_of_nonneg_left (hDiff u hu) hS.le).trans_eq
        (by rw [mul_comm, div_mul_cancel₀ _ hS.ne']))
    have hTotal := xNorm_add_le hDomain (x_sub hX.2.2 hp)
    rw [sub_add_sub_cancel] at hTotal
    linarith only [hTotal, hStep, hXClose]
  refine ⟨hClose, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · exact hArc.mono fun _ ⟨_, hf, _, hW, _⟩ =>
      ⟨hf u, hW u, (newton_energy_label c 2 (hf u) (hW u 3)).1⟩
  · intro m
    obtain ⟨B, hB⟩ := short_arc_label_bounds h hArc hMove m
    exact ⟨B, hB.mono fun _ hL => hL u hu⟩
  · exact tendsto_order.mpr ⟨fun ε hε => Eventually.of_forall fun _ =>
      hε.trans_le (Real.sqrt_nonneg _), fun ε hε => (hClose ε hε).mono fun _ hL => hL u hu⟩

end QG.Scalar.Fields
