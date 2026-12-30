import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFiniteGraph
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutFloors

/-! Relative homogeneous commutators for the installed laboratory prefix. -/

noncomputable section

open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false

variable {H : Hilbert} {c : Constants} {N : ℕ}

/-- The original finite laboratory generators have a relative clipped
commutator uniformly over both prefix endpoints and all positive clipping heights. -/
theorem idealColourFinite_moving_cut_commutator (P : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (U : Fin 2 → ℕ → ℕ → Op H)
    (hU : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ i M k, ∀ {d : ℝ}, 0 < d → ∀ v : H.E,
      let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
      let A := idealColourFinitePrefix w S U i M k
      ‖W (A v) - A (W v)‖ ≤ C * ‖W v‖ := by
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  obtain ⟨J, _, hComm⟩ := wickVertexDyadic_energyRelative_prefix P c R hρ hρ₀ hρ₁ hC₁ hC₂ q
  obtain ⟨B, hB, hPrice⟩ := splitting_stagePrice_bound (123+q)
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  have hℓ (n : ℕ) : 1 ≤ ℓ n := (idealColourCut_stage w n).1
  have hStage (n : ℕ) : ℓ n^(123+q) * Real.sqrt ((w.cap n : ℝ)+1) / r n ≤ B := by
    have hr : 2 ≤ r n := by
      simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : 1 ≤ w.d+n)
    have hc := Nat.cast_le (α := ℝ).mpr (hcap n)
    push_cast at hc
    have hc' : (w.cap n : ℝ) ≤ 2 * r n ^ 2 * (w.J n)^(-1/8 : ℝ) := by
      refine hc.trans ?_
      have hArg : 0 ≤ ((2 : ℝ)^(w.d+n))^2 * (w.J n)^(-1/8 : ℝ) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [(w.stage n).1]) _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hArg) (by norm_num)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (wickVertexDyadic_capStageBound hr (w.stage n).1 (w.stage n).2 hc')
      (pow_nonneg (zero_le_one.trans (hℓ n)) _)).trans (hPrice _ (w.stage n).1)
  refine ⟨max 1 (J*B), le_max_left _ _, ?_⟩
  intro i M k d hd₀ v W A
  have hCut := hComm S w.d ℓ (wickVertexDyadic_colourBlockPrefix w.d i M) w.I w.cap w.F
    (D := (2*w.C₁+1)*((k : ℝ)+1)) (by positivity [hC₁]) hB.le
    (fun n _ => hℓ n) (fun n _ => w.meets n) w.bounded (fun n _ => hStage n)
    (U i k) (hU i k) (Nat.cast_nonneg q) le_rfl (pow_pos hd₀ q) v
  exact hCut.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end QG.Scalar.Dynamics.Radiation
