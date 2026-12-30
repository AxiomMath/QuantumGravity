import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph

/-! The graph budget for the comoving velocity column. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Boson.Removal

set_option autoImplicit false

/-- One extra incident energy moment supplies the full order-sixteen graph
of the ordinary Stone insertion in the velocity column. -/
theorem newton_velocity_graph {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {v u K : H.E} {d : ℝ} {g : Amp},
      Amplitude g → Amplitude (weightAmp (labelWeight 17) g) →
      normAmp (weightAmp (labelWeight 17) g) ≤ L^2 →
      ∀ {G : Spectrum H}, Stone G (fun r => S.displacement (r • g)) →
        Graph G.operator v u → |d| ≤ L →
        (S.fock c.hbar).energy.graphBound 17 v L → (S.fock c.hbar).energy.graphBound 16 K L →
        (S.fock c.hbar).energy.graphBound 16 ((L*d) • v + L⁻¹ • (K - c.hbar • u)) (L^6) := by
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hbar : 0 ≤ c.hbar := c.quantum.le
  obtain ⟨C, hC, hLinear⟩ := ordinary_linear_energy_graph S c.quantum 16
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 + c.hbar * C)]
    with L hOne hLarge
  intro v u K d g hg hg17 hgNorm G hStone hu hd hv hK
  have hL : 0 ≤ L := zero_le_one.trans hOne
  obtain ⟨w, hw, hwN⟩ := hv
  obtain ⟨wK, hwK, hwKN⟩ := hK
  obtain ⟨wV, hwV, hwVN⟩ := powerMono hE (show (16 : ℝ) ≤ 17 by norm_num) hw
  obtain ⟨T, U, _, _, hUN, _, hT, hU, _⟩ := hLinear hg hg17 hStone
  have hInput : v = graphInverse E 1 (graphInverse E 16 w) :=
    ((graphInverse_iff hE 17 v w).mp hw).trans (graphInverse_add hE 1 16 w)
  have hOutput : u = T (graphInverse E 16 w) := by
    apply graphUnique hu
    rw [hInput]
    exact hT _
  have huInv : u = graphInverse E 16 (U w) := hOutput.trans (hU w)
  have hvInv := (graphInverse_iff hE 16 v wV).mp hwV
  have hKInv := (graphInverse_iff hE 16 K wK).mp hwK
  refine ⟨(L*d) • wV + L⁻¹ • (wK - c.hbar • U w), (graphInverse_iff hE 16 _ _).mpr ?_, ?_⟩
  · rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      map_sub, ContinuousLinearMap.map_smul_of_tower, ← hvInv, ← hKInv, ← huInv]
  have hUNorm : ‖U w‖ ≤ C * L^3 := calc
    _ ≤ ‖U‖ * ‖w‖ := U.le_opNorm w
    _ ≤ (C * normAmp (weightAmp (labelWeight 17) g)) * L :=
      mul_le_mul hUN hwN (norm_nonneg _) (mul_nonneg hC.le (Real.sqrt_nonneg _))
    _ ≤ (C * L^2) * L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgNorm hC.le) hL
    _ = _ := by ring
  have hVTerm : ‖(L*d) • wV‖ ≤ L^3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
    calc
      _ ≤ L * L * L := by gcongr; exact hwVN.trans hwN
      _ = _ := by ring
  have hKTerm : ‖wK - c.hbar • U w‖ ≤ L + c.hbar * (C * L^3) := calc
    _ ≤ ‖wK‖ + ‖c.hbar • U w‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hbar]
      exact add_le_add hwKN (mul_le_mul_of_nonneg_left hUNorm hbar)
  have hInv : ‖(L⁻¹ : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL)]
    exact inv_le_one_of_one_le₀ hOne
  have hLPow : L ≤ L^3 := by simpa using (pow_le_pow_right₀ hOne (show 1 ≤ (3 : ℕ) by decide))
  calc
    _ ≤ ‖(L*d) • wV‖ + ‖L⁻¹ • (wK - c.hbar • U w)‖ := norm_add_le _ _
    _ ≤ L^3 + ‖wK - c.hbar • U w‖ := by
      rw [norm_smul (L⁻¹ : ℝ)]
      exact add_le_add hVTerm (mul_le_of_le_one_left (norm_nonneg _) hInv)
    _ ≤ L^3 + (L + c.hbar * (C * L^3)) := add_le_add le_rfl hKTerm
    _ ≤ L^3 + (L^3 + c.hbar * (C * L^3)) := by gcongr
    _ = (2 + c.hbar * C) * L^3 := by ring
    _ ≤ L * L^3 := mul_le_mul_of_nonneg_right hLarge (pow_nonneg hL _)
    _ = L^4 := by ring
    _ ≤ L^6 := pow_le_pow_right₀ hOne (by decide)

end QG.Scalar.Fields
