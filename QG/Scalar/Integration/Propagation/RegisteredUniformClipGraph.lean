import QG.Scalar.Scattering.Radial.RadialClipGraphAssembly

/-! The joint graph price at a fixed order depends on the upper mesh
and the cell clip constant before the insertion is selected. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel Canonical.RadialDelay Canonical.UpperClock Scattering QG.Spectral
open private edgePrice edgePrice_ge_one upperClip_global
  from QG.Scalar.Scattering.Radial.RadialClipGraphAssembly
open private upperPowerGraphBound upperGraphRatio upperGraphRatio_ge_one unitary_commutes_upperBand
  from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The same graph bound works for every unitary satisfying the fixed
clip estimate at order `r` on each upper cell. -/
theorem upper_graphs_of_cell_clip_uniform {c : Constants}
    (x : Realized c) (M : UpperMesh) (r : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ B > (0 : ℝ), ∀ U : Unitary x.H x.H,
      (∀ j, Commute (unitaryOp U) (cellProjection x M j)) →
      (∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) =
        x.F.energy.P (Iio (c.mass * M.B)) v) →
      (∀ (j L : ℕ) (v : x.H.E), cellProjection x M j v = v →
        ‖radialClip (radialNumber x) 0 L r (U v)‖ ≤ C *
          (‖radialClip (radialNumber x) 0 L r v‖ + (1 + M.edge (j+1)) ^ (66*r) * ‖v‖)) →
      ∀ v n e, Graph (x.F.number.power ((66*r : ℕ) : ℝ)) v n →
        Graph (x.F.energy.power ((66*r : ℕ) : ℝ)) v e →
        ∃ a b, Graph (x.F.number.power (r : ℝ)) (U v) a ∧
          Graph (x.F.energy.power (r : ℝ)) (U v) b ∧ ‖a‖ + ‖b‖ ≤ B * (‖n‖ + ‖e‖) := by
  let K := edgePrice c ^ (66*r)
  let E := upperGraphRatio c M ^ (r : ℝ)
  have hK : 1 ≤ K := one_le_pow₀ (edgePrice_ge_one c)
  have hE : 0 < E :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (upperGraphRatio_ge_one c M)) _
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hr : (r : ℝ) ≤ ((66*r : ℕ) : ℝ) := by
    exact_mod_cast (show r ≤ 66*r by omega)
  refine ⟨2*C*K + E, add_pos_of_nonneg_of_pos (by positivity) hE, ?_⟩
  intro U hCell hBelow hClip v n e hn he
  obtain ⟨n', hn', hnBound⟩ := powerMono (radialNumber_nonnegative x) hr hn
  obtain ⟨a, ha, haBound⟩ := radialClip_graphBound (x := x) (r := r)
    (v := U v) (C := 2*C*(‖n‖ + K*‖e‖)) (fun L =>
      (upperClip_global U hCell hBelow hC r L (fun j w hw => hClip j L w hw) he).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left ((radialClip_norm_le_of_graph hn' L).trans hnBound) _)
          (by positivity)))
  obtain ⟨e', he', heBound⟩ := powerMono (fockEnergy_nonnegative x.F) hr he
  obtain ⟨b, hb, hbBound⟩ := upperPowerGraphBound U (unitary_commutes_upperBand U hCell hBelow)
    (r : ℝ) (Nat.cast_nonneg r) he'
  have hbTotal : ‖b‖ ≤ E * ‖e‖ := hbBound.trans (mul_le_mul_of_nonneg_left heBound hE.le)
  refine ⟨a, b, ha, hb, (add_le_add haBound hbTotal).trans ?_⟩
  calc
    2*C*(‖n‖ + K*‖e‖) + E*‖e‖ ≤ 2*C*(K*‖n‖ + K*‖e‖) + E*(‖n‖ + ‖e‖) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left (norm_nonneg n) hK) _)
          (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg n)) hE.le)
    _ = (2*C*K + E)*(‖n‖ + ‖e‖) := by ring

end QG.Scalar.Integration
