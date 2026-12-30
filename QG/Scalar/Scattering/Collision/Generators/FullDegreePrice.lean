import QG.Scalar.Scattering.Collision.Generators.FullDegreeCore

/-! Sharp fixed-degree energy prices for the actual ordered core expansion. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

open private exists_adjustedPair_small_bound from QG.Scalar.Scattering.Collision.Generators.FullSmallGraph
open private higherOrdinaryBlock_liftIntegrable_of_univ from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail

/-- Cubic small-energy price for the two full-Fock marked lifts, including
their lowering orientations and every spectator occupation. -/
def CubicMarkedCountBound {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) : Prop :=
  ∃ δ > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
    CollisionLiftBoundAt p (originalMarkBlock A c + addedMarkBlock A c) D
      (K * (D^3 * (1+|Real.log D|)^b))

namespace FullCollisionCoreBounds

open private degreeBaseBlock degreeBaseBlock_integrable from QG.Scalar.Scattering.Collision.Generators.FullDegreeCore

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

private theorem degreeBaseBlock_small_price (hm : CubicMarkedCountBound p A) (j : ℕ) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      CollisionLiftBoundAt p (degreeBaseBlock A c j) D
        (K * (D^(j-2) * (1+|Real.log D|)^b)) := by
  by_cases h4 : j = 4
  · subst j
    obtain ⟨δ, hδ, K, hK, hb⟩ := exists_adjustedPair_small_bound p A
    exact ⟨δ, hδ, K, hK, 6, fun D hD => by simpa [degreeBaseBlock] using hb D hD⟩
  by_cases h5 : j = 5
  · subst j
    obtain ⟨δ, hδ, K, hK, b, hb⟩ := hm
    exact ⟨δ, hδ, K, hK, b, fun D hD => by simpa [degreeBaseBlock] using hb D hD⟩
  refine ⟨1, zero_lt_one, 0, le_rfl, 0, fun D _ N u v _ _ _ => ?_⟩
  simp only [degreeBaseBlock, h4, h5, ite_false, zero_mul, norm_le_zero_iff]
  unfold collisionCoreElement liftElement
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun n _ => lifted_zero_block p _ _ _ _ u v rfl

private theorem ordinary_fixed_small_price (j : ℕ) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      CollisionLiftBoundAt p (higherOrdinaryBlock A c {j}) D
        (K * (D^(j-2) * (1+|Real.log D|)^b)) := by
  by_cases hj : 5 ≤ j
  · obtain ⟨J, hJ, hLift⟩ := exists_ordinary_exact_band_sum c j hj
    let V := 1 + |Real.log c.vertex|
    let b := (j-2)*j+j
    let K := J * (c.vertex)^(j-2) * V^b
    refine ⟨1/c.vertex, by positivity [vertex_pos c], K, by positivity [vertex_pos c], b, ?_⟩
    intro D hD N u v hu hv _
    have hU : c.vertex * D ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (vertex_pos c)).mp hD.2
    have hb := higherOrdinaryBlock_collisionCoreElement_le p A
      (fun M a b => hLift p A M D a b hD.1 hU) u v hu hv
    refine hb.trans ?_
    let W := 1 + |Real.log D|
    have hlog : 1 + |Real.log (c.vertex*D)| ≤ V * W := by
      rw [Real.log_mul (vertex_pos c).ne' hD.1.ne']
      have hh := abs_add_le (Real.log c.vertex) (Real.log D)
      have hp := mul_nonneg (abs_nonneg (Real.log c.vertex)) (abs_nonneg (Real.log D))
      unfold V W
      nlinarith
    have hN : (1 : ℝ) ≤ (N : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [mul_pow]
    change J * ((c.vertex^(j-2) * D^(j-2)) * (1 + |Real.log (c.vertex*D)|)^b) *
      ‖u‖ * ‖v‖ ≤ _
    calc
      _ ≤ J * ((c.vertex^(j-2) * D^(j-2)) * (V*W)^b) * ‖u‖ * ‖v‖ := by
        gcongr
        positivity [vertex_pos c, hD.1]
      _ = K * (D^(j-2) * W^b) * 1 * ‖u‖ * ‖v‖ := by
        unfold K
        rw [mul_pow]
        ring
      _ ≤ _ := by
        have hKD : 0 ≤ K * (D ^ (j-2) * W^b) := by dsimp only [K, W, V]; positivity [vertex_pos c, hD.1]
        gcongr
  · refine ⟨1, zero_lt_one, 0, le_rfl, 0, fun D _ N u v _ _ _ => ?_⟩
    simp only [zero_mul, norm_le_zero_iff]
    unfold collisionCoreElement liftElement
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun n _ => lifted_zero_block p _ _ _ _ u v ?_
    by_cases he : (a-n)+(b-n) = j <;> simp [higherOrdinaryBlock, he, hj]

/-- Individual degrees retain their exact power after the physical core lift.
The only additional input is the cubic price for the two marked lifts. -/
theorem exists_fixedDegreeCoreStep_small_price (hm : CubicMarkedCountBound p A) (j : ℕ) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℕ,
      ∀ D ∈ Ioc (0 : ℝ) δ, ∀ N (u : collisionCoreSubmodule x),
        boundedEnergy x D u → finiteCount x N u →
        ‖(h.fixedDegreeCoreStep hreserve j u : x.H.E)‖ ≤
          K * (D^(j-2) * (1+|Real.log D|)^b) * ((N : ℝ)+1) * ‖u‖ := by
  obtain ⟨δ, hδ, K, hK, b, hb⟩ := degreeBaseBlock_small_price hm j
  obtain ⟨ε, hε, L, hL, a, ha⟩ := ordinary_fixed_small_price (p := p) (A := A) j
  refine ⟨min δ ε, lt_min hδ hε, K+L, add_nonneg hK hL, b+a, ?_⟩
  intro D hD N u hu hn
  let W := 1 + |Real.log D|
  have hW : 1 ≤ W := le_add_of_nonneg_right (abs_nonneg _)
  have hba := hb D ⟨hD.1,hD.2.trans (min_le_left _ _)⟩
  have hab := ha D ⟨hD.1,hD.2.trans (min_le_right _ _)⟩
  have htot := collisionLiftBoundAt_add (degreeBaseBlock_integrable h j)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary {j}) hba hab
  have hn' : ‖(h.fixedDegreeCoreStep hreserve j u : x.H.E)‖ ≤
      (K*(D^(j-2)*W^b) + L*(D^(j-2)*W^a)) * ((N : ℝ)+1) * ‖u‖ :=
    collisionLiftCoreOperator_norm_le_at _ _ _ (by positivity [hD.1]) htot N u hu hn
  refine hn'.trans ?_
  rw [add_mul (K : ℝ) L (D^(j-2)*W^(b+a))]
  have hDpow : 0 ≤ D^(j-2) := pow_nonneg hD.1.le _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hW (Nat.le_add_right b a)) hDpow) hK)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hW (Nat.le_add_left a b)) hDpow) hL)


end FullCollisionCoreBounds
end QG.Scalar.Scattering
