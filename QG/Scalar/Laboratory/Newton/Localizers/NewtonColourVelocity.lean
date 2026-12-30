import QG.Scalar.Fields.Newton.Profiles.NewtonVelocityGraph
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! The order-sixteen free-energy budget for the Newton colour velocity. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

/-- The joint incident graph and the joint remainder graph give a
free-energy graph bound for the colour velocity. -/
theorem newton_colour_velocity {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {v u K : H.E} {d : ℝ} {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 17) g) → normAmp (weightAmp (labelWeight 17) g) ≤ L^2 →
      ∀ {G : Spectrum H}, Stone G (fun r => S.displacement (r • g)) →
        Graph G.operator v u → |d| ≤ L^3 →
        (S.jointEnergy c.hbar 1).graphBound 17 v (L^(1/4 : ℝ)) →
        (S.jointEnergy c.hbar 1).graphBound 16 K L →
        (S.fock c.hbar).energy.graphBound 16 (d • v + (K - c.hbar • u)) (L^7 * L^(1/4 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Fields.newton_velocity_graph (c := c) S]
    with L hL hVelocity
  intro v u K d g hg hgWeight hgNorm G hStone hu hd hv hK
  have hLpos := zero_lt_one.trans_le hL
  let E := (S.fock c.hbar).energy
  have hQuarter : L^(1/4 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4 : ℝ) ≤ 1)
  obtain ⟨y, hy, hyNorm⟩ :=
    NewtonWeight.joint.free (c := c) (S := S) (by norm_num : (0 : ℝ) ≤ 17) hv
  have hvFree : E.graphBound 17 v L := ⟨y, hy, hyNorm.trans hQuarter⟩
  have hKFree : E.graphBound 16 K L :=
    NewtonWeight.joint.free (c := c) (S := S) (by norm_num) hK
  have hdScaled : |d / L^2| ≤ L := by
    rw [abs_div, abs_of_pos (pow_pos hLpos 2), div_le_iff₀ (pow_pos hLpos 2)]
    exact hd.trans_eq (by ring)
  obtain ⟨z, hz, hzNorm⟩ := hVelocity hg hgWeight hgNorm hStone hu hdScaled hvFree hKFree
  have hScaled : Graph (E.power 16)
      (L • ((L * (d / L^2)) • v + L⁻¹ • (K - c.hbar • u))) (L • z) :=
    graphMem.mpr (((E.power 16).graph.restrictScalars ℝ).smul_mem L (graphMem.mp hz))
  have hScalar : L * (L * (d / L^2)) = d := by
    field_simp [hLpos.ne']
  rw [smul_add, smul_smul, smul_smul, hScalar, mul_inv_cancel₀ hLpos.ne', one_smul] at hScaled
  refine ⟨L • z, hScaled, ?_⟩
  calc
    ‖L • z‖ = L * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hLpos.le]
    _ ≤ L * L^6 := mul_le_mul_of_nonneg_left hzNorm hLpos.le
    _ = L^7 := by ring
    _ ≤ L^7 * L^(1/4 : ℝ) :=
      le_mul_of_one_le_right (pow_nonneg hLpos.le _) (Real.one_le_rpow hL (by norm_num))

end QG.Scalar.Laboratory
