import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows
import QG.Scalar.Integration.Registered
import QG.Scalar.Dynamics.Einstein.MarkedWords.PlacedKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.UniformOrder

/-! Higher energy price of the actual placed generator minus a capped column. -/

noncomputable section

open Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness QG.Approximation
open QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem restoredKick_capped {c : Constants} {A B q : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q) {v : completedHilbert.E}
    (hv : ShiftCap c (B * A^(5/3 : ℝ)) v) :
    (base c).F.energy.graphBound q v ((1 + B)^q * A^((5/3 : ℝ)*q) * ‖v‖) := by
  let R := A^(5/3 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hA (by norm_num)
  have hR₀ := zero_le_one.trans hR
  have hA₀ := zero_le_one.trans hA
  obtain ⟨a, ha, haN⟩ := reached_wait_capped_power (base c).F.energy
    (freeOrbit (base c).F c.quantum).positive (mul_nonneg hB hR₀) hq hv
  have hScale : (1 + B*R)^q ≤ (1 + B)^q * A^((5/3 : ℝ)*q) := calc
    _ ≤ ((1 + B)*R)^q := Real.rpow_le_rpow (by positivity) (by
      rw [add_mul, one_mul]
      exact add_le_add_left hR _) hq
    _ = _ := by rw [Real.mul_rpow (by positivity) hR₀, Real.rpow_mul hA₀]
  exact ⟨a, ha, haN.trans (mul_le_mul_of_nonneg_right hScale (norm_nonneg v))⟩

/-- Propagate the order-six input and the restored generator in their own
energy orders, then subtract the capped approximating column. -/
theorem restored_kick_power {c : Constants} (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) (w : Field (finalCut F p o)) (z : Label)
    (hIn : PowerOrderOn (base c).F.energy F.placement.map.symm univ 6 5)
    (hOut : PowerOrderOn (base c).F.energy F.placement.map univ 4 4)
    {U W : ℝ → Unitary completedHilbert completedHilbert}
    (hU : UniformOrder (base c).F.energy U 6) (hW : UniformOrder (base c).F.energy W (46/15))
    {K D C : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hC : 0 ≤ C) :
    ∃ M ≥ (0 : ℝ), ∀ L ≥ (1 : ℝ), ∀ t : ℝ, |t| = L → ∀ A ≥ (1 : ℝ), ∀ v d y,
      ShiftCap c (K*A^(5/3 : ℝ)) v → ShiftCap c (D*A^(5/3 : ℝ)) y →
      ‖y‖ ≤ C*L^(23/15 : ℝ)*A^(23/15 : ℝ)*‖v‖ →
      let Γ := F.placement.map.symm.trans (finalCut F p o).J
      Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (Γ (U L v)) d →
      (base c).F.energy.graphBound (46/15) (W L (Γ.symm d)-y)
        (M*A^(10 : ℝ)*(L^(23/15 : ℝ)*‖v‖)) := by
  obtain ⟨I, hI, hMapU⟩ := hU
  obtain ⟨O, hO, hMapW⟩ := hW
  obtain ⟨G, hG, hKick⟩ := placed_kick_higher w (lateShear c) completedSectors whiteBasis rfl rfl
    F.placement.map hIn hOut z
  let M₁ := O*G*I*(1 + K)^(6 : ℝ)
  let M₂ := C*(1 + D)^(46/15 : ℝ)
  have hK₀ := zero_le_one.trans hK
  have hD₀ := zero_le_one.trans hD
  have hG₀ := zero_le_one.trans hG
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  refine ⟨M₁+M₂, add_nonneg hM₁ hM₂, ?_⟩
  intro L hL t ht A hA v d y hvCap hyCap hyNorm Γ hd
  have hA_pos := zero_lt_one.trans_le hA
  have hL_pos := zero_lt_one.trans_le hL
  have hLng : L^(3/2 : ℝ) ≤ L^(23/15 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  obtain ⟨a, ha, haN⟩ := restoredKick_capped hA hK₀ (by norm_num : (0 : ℝ) ≤ 6) hvCap
  rw [show (5/3 : ℝ)*6 = 10 by norm_num] at haN
  obtain ⟨u, hu, huN⟩ := hMapU L hL v a ha
  obtain ⟨e, he, heGraph⟩ := hKick hL t ht hu
  have hed : e = d := graphUnique he hd
  subst e
  have heGraph' : (base c).F.energy.graphBound (46/15) (Γ.symm d)
      (G * L^(3/2 : ℝ) * ‖u‖) := heGraph
  obtain ⟨b, hb, hbN⟩ := heGraph'
  obtain ⟨g, hg, hgN⟩ := hMapW L hL (Γ.symm d) b hb
  obtain ⟨(j : completedHilbert.E), hj, hjN⟩ := restoredKick_capped hA hD₀ (by norm_num : (0 : ℝ) ≤ 46/15) hyCap
  have hgPrice : ‖g‖ ≤ M₁ * A^(10 : ℝ) * (L^(23/15 : ℝ)*‖v‖) := calc
    _ ≤ O * (G * L^(23/15 : ℝ) * (I * ((1 + K)^(6 : ℝ)*A^(10 : ℝ)*‖v‖))) := by
      refine hgN.trans (mul_le_mul_of_nonneg_left (hbN.trans ?_) hO)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hLng hG₀)
        (huN.trans (mul_le_mul_of_nonneg_left haN hI))
        (norm_nonneg u) (by positivity)
    _ = _ := by dsimp only [M₁]; ring
  have hjPrice : ‖j‖ ≤ M₂ * A^(10 : ℝ) * (L^(23/15 : ℝ)*‖v‖) := calc
    _ ≤ (1 + D)^(46/15 : ℝ) * A^((5/3 : ℝ)*(46/15)) *
        (C*L^(23/15 : ℝ)*A^(23/15 : ℝ)*‖v‖) :=
      hjN.trans (mul_le_mul_of_nonneg_left hyNorm (by positivity))
    _ = M₂ * (A^((5/3 : ℝ)*(46/15))*A^(23/15 : ℝ)) * (L^(23/15 : ℝ)*‖v‖) := by
      dsimp only [M₂]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hA_pos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hM₂)
        (by positivity)
  refine ⟨g-j, graphSub hg hj, (norm_sub_le _ _).trans ?_⟩
  rw [add_mul, add_mul]
  exact add_le_add hgPrice hjPrice

end QG.Scalar.Dynamics.Radiation.ShiftRows
