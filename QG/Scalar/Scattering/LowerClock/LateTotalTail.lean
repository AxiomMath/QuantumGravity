import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn
import QG.Scalar.Scattering.Collision.Generators.FullTruncatedSmallPower
import QG.Scalar.Scattering.LowerClock.LowerGainPrices

/-! High-occupation tails of the exact lower total action. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical LogMass
open Canonical.LowerClock (totalAction totalRadial)

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private rareReturn_radialTotal_boundedEnergy rareReturn_radialTotal_contract
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn

/-- Truncating the ordinary degrees in both graph columns leaves a
finite-count approximation to the actual total action. Its error is
uniform in the input occupation bound. -/
theorem late_total_tail {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {w : ℕ → Option ℝ}
    (core : FullCollisionCoreBounds p A) (hr : OrdinaryBandReserve p A)
    (g : GeneratorLaw p A true) (T : Carrier x ϑ w) (B : ℝ) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → c.vertex * (Real.exp 1 * h) ≤ 1 →
      ∀ (N : ℕ) (u : collisionCoreSubmodule x), boundedEnergy x h u → finiteCount x N u →
        ∃ v : x.H.E, finiteCount x (N + (k + 2)) v ∧
          ‖LowerClock.totalAction g T B u - v‖ ≤ C * h ^ k * ‖(u : x.H.E)‖ := by
  let Q := ∑' j, ordinaryDegreeBudget 1 0 (Ioi (k + 2)) j
  have hQ : 0 ≤ Q := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one _ _)
  let R := (c.vertex * Real.exp 1) ^ k * Q
  have hR : 0 ≤ R := by dsimp only [R]; positivity [vertex_pos c]
  let α := -(1 / 4 : ℂ)
  refine ⟨2 * ‖α‖ * ‖T.op‖ * R, by positivity, ?_⟩
  intro h hh hsmall N u hu hN
  let H := Real.exp 1 * h
  have hH : 0 < H := by dsimp only [H]; positivity
  have htail : ‖core.selectedOrdinaryBandOperator hr (Ioi (k + 2)) H‖ ≤ R * h ^ k := by
    have ht := core.ordinaryBandOperator_truncation_error hr k hH.le hsmall
    rw [core.ordinaryBandOperator_eq_selected_add hr (Iic (k + 2)),
      add_sub_cancel_left, compl_Iic] at ht
    refine ht.trans ?_
    have hp := Real.rpow_le_rpow_of_exponent_ge (mul_pos (vertex_pos c) hH) hsmall
      (show (k : ℝ) ≤ (k : ℝ) + 3 / 4 by linarith)
    rw [Real.rpow_natCast] at hp
    refine (mul_le_mul_of_nonneg_right hp hQ).trans_eq ?_
    change (c.vertex * (Real.exp 1 * h)) ^ k * Q = _
    rw [← mul_assoc, mul_pow]
    dsimp only [R]
    ring
  have hError (z : collisionCoreSubmodule x) (hz : boundedEnergy x H z) :
      ‖core.fullCoreOperator z - core.truncatedCoreOperator hr k z‖ ≤
        R * h ^ k * ‖(z : x.H.E)‖ := by
    rw [core.truncatedCoreOperator_eq_full_sub hr k H z hz, sub_sub_cancel]
    exact ((core.selectedOrdinaryBandOperator hr (Ioi (k + 2)) H).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right htail (norm_nonneg _))
  let L := totalRadial T B
  have hLcount {m : ℕ} {z : x.H.E} (hz : finiteCount x m z) : finiteCount x m (L z) :=
    LowerClock.low_finiteCount B (UpperClock.carrier_finiteCount T m (LowerClock.low_finiteCount B hz))
  let z : collisionCoreSubmodule x := ⟨L u, LowerClock.totalRadial_core T B u.property⟩
  have hEz : boundedEnergy x H z :=
    rareReturn_radialTotal_boundedEnergy T (occupationRadialCarrier_restScreen x ϑ w) B hu
  have hEu : boundedEnergy x H u := boundedEnergy_mono
    (le_mul_of_one_le_left hh.le (Real.one_le_exp_iff.mpr zero_le_one)) hu
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g L (fun _ h => LowerClock.totalRadial_core T B h)
  have h₁ : K₁ u = core.fullCoreOperator u :=
    lowerGain_generator_eq core g u (collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u)
  have h₂ : K₂ u = core.fullCoreOperator z :=
    lowerGain_generator_eq core g z
      (collisionColumn_graph g L (fun _ h => LowerClock.totalRadial_core T B h) u)
  let v₁ := core.truncatedCoreOperator hr k u
  let v₂ := core.truncatedCoreOperator hr k z
  let e₁ := core.fullCoreOperator u - v₁
  let e₂ := core.fullCoreOperator z - v₂
  have hc₁ : finiteCount x (N + (k + 2)) (L v₁) :=
    hLcount (core.truncatedCoreOperator_count hr k N u hN)
  have hc₂ : finiteCount x (N + (k + 2)) v₂ :=
    core.truncatedCoreOperator_count hr k N z (hLcount hN)
  refine ⟨α • (L v₁ + v₂), ?_, ?_⟩
  · unfold finiteCount at hc₁ hc₂ ⊢
    rw [map_smul, map_add, hc₁, hc₂]
  · have he₁ : ‖L e₁‖ ≤ ‖T.op‖ * (R * h ^ k * ‖(u : x.H.E)‖) :=
      (rareReturn_radialTotal_contract T B _).trans
        (mul_le_mul_of_nonneg_left (hError u hEu) (norm_nonneg _))
    have he₂ : ‖e₂‖ ≤ R * h ^ k * (‖T.op‖ * ‖(u : x.H.E)‖) :=
      (hError z hEz).trans
        (mul_le_mul_of_nonneg_left (rareReturn_radialTotal_contract T B _) (by positivity))
    change ‖α • (L (K₁ u) + K₂ u) - α • (L v₁ + v₂)‖ ≤ _
    rw [h₁, h₂, ← smul_sub, add_sub_add_comm, ← map_sub]
    change ‖α • (L e₁ + e₂)‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ ‖α‖ * (‖L e₁‖ + ‖e₂‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖α‖ * (‖T.op‖ * (R * h ^ k * ‖(u : x.H.E)‖) +
          R * h ^ k * (‖T.op‖ * ‖(u : x.H.E)‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) (norm_nonneg _)
      _ = _ := by ring

end QG.Scalar.Scattering
