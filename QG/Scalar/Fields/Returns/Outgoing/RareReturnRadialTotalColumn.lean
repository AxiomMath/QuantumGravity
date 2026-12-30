import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCarrierEnergy
import QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal

/-! The actual total and compressed total first insertion columns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical LogMass Recognition
open Canonical.LowerClock (low totalRadial totalAction gate gateCore)

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private gate_apply_energy from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {full : Bool} {ϑ : Cutoff} {w : ℕ → Option ℝ}

private theorem rareReturn_generator_boundedEnergy (g : GeneratorLaw p A full) {h : ℝ}
    {u v : x.H.E} (hu : boundedEnergy x h u) (hg : Graph x.K.operator u v) :
    boundedEnergy x h v := by
  have hk := generator_charge g (measurable_fst (measurableSet_Iic (a := h))) hg
  rw [← x.F.totalEnergy _ measurableSet_Iic, show x.F.energy.P (Iic h) u = u from hu] at hk
  exact (graphValue hk hg.choose).symm.trans (graphValue hg hg.choose)

private theorem rareReturn_low_preservesEnergy (B : ℝ) {h : ℝ} {u : x.H.E}
    (hu : boundedEnergy x h u) : boundedEnergy x h (low x B u) := by
  rw [LowerClock.low, x.F.totalEnergy _ measurableSet_Ioo]
  exact charge_cut_energy (measurable_fst measurableSet_Ioo) hu

private theorem rareReturn_gate_preservesEnergy (B : ℝ) {h : ℝ} {u : x.H.E}
    (hu : boundedEnergy x h u) : boundedEnergy x h (gate x B u) := by
  change x.F.energy.P (Iic h) (gate x B u) = gate x B u
  rw [← gate_apply_energy x B _ measurableSet_Iic, show x.F.energy.P (Iic h) u = u from hu]

private theorem rareReturn_radialTotal_contract (T : Carrier x ϑ w) (B : ℝ) (u : x.H.E) :
    ‖totalRadial T B u‖ ≤ ‖T.op‖ * ‖u‖ := by
  have h (v : x.H.E) : ‖low x B v‖ ≤ ‖v‖ :=
    (fromSpectral x.F.energy).toEvents.contract measurableSet_Ioo v
  exact (h _).trans ((T.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)))

private theorem rareReturn_radialTotal_boundedEnergy (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (B : ℝ) {h : ℝ} {u : x.H.E}
    (hu : boundedEnergy x h u) :
    boundedEnergy x (Real.exp 1 * h) (totalRadial T B u) :=
  rareReturn_low_preservesEnergy B (rareReturn_radialCarrier_boundedEnergy T hscreen
    (rareReturn_low_preservesEnergy B hu))

private theorem rareReturn_totalColumn_support_norm (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) (hscreen : OccupationRadialRestScreen x ϑ w) (B : ℝ)
    {δ C h : ℝ} (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hh : 0 < h) (hδ : Real.exp 1 * h ≤ δ) (N : ℕ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x h u) (hN : finiteCount x N u) :
    boundedEnergy x (Real.exp 1 * h) (totalAction g T B u) ∧
      ‖totalAction g T B u‖ ≤
        (C * ((N : ℝ)+1) * ‖T.op‖ * (1 + Real.exp 1 ^ 2 * 2 ^ 6) / 4) *
          (h^2 * (1 + |Real.log h|)^6) * ‖(u : x.H.E)‖ := by
  let D := totalRadial T B
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g D (fun _ h => LowerClock.totalRadial_core T B h)
  have h₁ : Graph x.K.operator u (K₁ u) := collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u
  have h₂ : Graph x.K.operator (D u) (K₂ u) :=
    collisionColumn_graph g D (fun _ h => LowerClock.totalRadial_core T B h) u
  have hDu := rareReturn_radialTotal_boundedEnergy T hscreen B hu
  have hDN := LowerClock.low_finiteCount B
    (UpperClock.carrier_finiteCount T N (LowerClock.low_finiteCount B hN))
  have hexp : h ≤ Real.exp 1 * h :=
    le_mul_of_one_le_left hh.le (Real.one_le_exp_iff.mpr zero_le_one)
  have hK₁ := hsmall h ⟨hh, hexp.trans hδ⟩ N u (K₁ u) hu hN h₁
  have hK₂ := hsmall (Real.exp 1 * h) ⟨by positivity, hδ⟩ N (D u) (K₂ u) hDu hDN h₂
  have hE₁ := rareReturn_radialTotal_boundedEnergy T hscreen B (rareReturn_generator_boundedEnergy g hu h₁)
  have hE₂ := rareReturn_generator_boundedEnergy g hDu h₂
  change (x.F.energy.P (Iic (Real.exp 1*h))) (D (K₁ u)) = D (K₁ u) at hE₁
  change (x.F.energy.P (Iic (Real.exp 1*h))) (K₂ u) = K₂ u at hE₂
  refine ⟨?_, ?_⟩
  · change (x.F.energy.P (Iic (Real.exp 1*h))) ((-(1 / 4 : ℂ)) • (D (K₁ u) + K₂ u)) =
      (-(1 / 4 : ℂ)) • (D (K₁ u) + K₂ u)
    rw [map_smul, map_add, hE₁, hE₂]
  · let L := 1 + |Real.log h|
    have hL : 0 ≤ L := by positivity
    have hlog : 1 + |Real.log (Real.exp 1 * h)| ≤ 2 * L := by
      rw [Real.log_mul (Real.exp_pos _).ne' hh.ne', Real.log_exp]
      have ha := abs_add_le (1 : ℝ) (Real.log h)
      rw [abs_one] at ha
      dsimp only [L]
      linarith only [ha, abs_nonneg (Real.log h)]
    have hrow : (Real.exp 1 * h)^2 * (1 + |Real.log (Real.exp 1 * h)|)^6 ≤
        (Real.exp 1 ^ 2 * 2 ^ 6) * (h^2 * L^6) := by
      calc
        _ ≤ (Real.exp 1 * h)^2 * (2*L)^6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 6) (sq_nonneg _)
        _ = _ := by ring
    have hterm₁ : ‖D (K₁ u)‖ ≤ ‖T.op‖ * (C * ((N : ℝ)+1) * (h^2 * L^6) * ‖(u : x.H.E)‖) :=
      (rareReturn_radialTotal_contract T B _).trans (mul_le_mul_of_nonneg_left hK₁ (norm_nonneg _))
    have hterm₂ : ‖K₂ u‖ ≤
        C * ((N : ℝ)+1) * ((Real.exp 1 ^ 2 * 2 ^ 6) * (h^2 * L^6)) *
          (‖T.op‖ * ‖(u : x.H.E)‖) :=
      hK₂.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hrow (by positivity))
        (rareReturn_radialTotal_contract T B _) (norm_nonneg _) (by positivity))
    change ‖(-(1 / 4 : ℂ)) • (D (K₁ u) + K₂ u)‖ ≤ _
    rw [norm_smul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm₁ hterm₂))
      (by positivity)).trans_eq (by dsimp only [L]; ring)

/-- Both the actual total anticommutator and its physical gated subtraction
have the stated Hilbert and full outgoing homogeneous first-column bound.
Constants are uniform over the input sublevel and cutoff threshold. -/
theorem rareReturn_lowerClock_total_and_inside_homogeneous (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) (hscreen : OccupationRadialRestScreen x ϑ w) (B : ℝ)
    {δ C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hsmall : LowerClockSmallGraph x δ C) (N : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → Real.exp 1 * h ≤ δ →
      ∀ u : collisionCoreSubmodule x, boundedEnergy x h u → finiteCount x N u →
      ∀ W ∈ ({totalAction g T B, lowerClock_insideTotal g T B} :
        Set (collisionCoreSubmodule x →ₗ[ℂ] x.H.E)),
        let P := M * (h^2 * (1 + |Real.log h|)^6) * ‖(u : x.H.E)‖
        ‖W u‖ ≤ P ∧
          ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (W u) z ∧
            ‖z‖ ≤ (Real.exp 1 * h)^q * P := by
  let M := C * ((N : ℝ)+1) * ‖T.op‖ * (1 + Real.exp 1 ^ 2 * 2 ^ 6) / 4
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro h hh hδ u hu hN W hW
  let P := M * (h^2 * (1 + |Real.log h|)^6) * ‖(u : x.H.E)‖
  have hpair : boundedEnergy x (Real.exp 1 * h) (W u) ∧ ‖W u‖ ≤ P := by
    rcases hW with hW | hW
    · rw [hW]
      exact rareReturn_totalColumn_support_norm g T hscreen B hC hsmall hh hδ N u hu hN
    · have h' : W = lowerClock_insideTotal g T B := hW
      rw [h']
      have hg := rareReturn_totalColumn_support_norm g T hscreen B hC hsmall hh hδ N
        (gateCore B u) (rareReturn_gate_preservesEnergy B hu) (LowerClock.gate_finiteCount x B hN)
      change boundedEnergy x (Real.exp 1 * h) (gate x B (totalAction g T B (gateCore B u))) ∧
        ‖gate x B (totalAction g T B (gateCore B u))‖ ≤ P
      have hm : 0 ≤ M := by dsimp only [M]; positivity
      exact ⟨rareReturn_gate_preservesEnergy B hg.1, (lowerClock_gate_contract B _).trans
        (hg.2.trans (mul_le_mul_of_nonneg_left (lowerClock_gate_contract B _) (by positivity)))⟩
  obtain ⟨z, hz, hn⟩ := hardShiftHomogeneousGraph_of_cut (by positivity) hq hpair.1
  exact ⟨hpair.2, z, hz, hn.trans (mul_le_mul_of_nonneg_left hpair.2 (by positivity))⟩

end QG.Scalar.Fields
