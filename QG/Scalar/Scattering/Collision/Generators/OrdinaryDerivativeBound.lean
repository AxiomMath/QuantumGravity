import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMassReserve

/-! The quarter-power estimate on the whole ordinary mass window. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

private theorem exists_quarterPowerLog_bound (b : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Icc (0 : ℝ) 1, z^(1/4 : ℝ) * (1+Real.log (1/z))^b ≤ L := by
  let f (z : ℝ) := z^(1/4 : ℝ) * (1+Real.log (1/z))^b
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro z hz
    by_cases hzero : z = 0
    · subst z
      have hf₀ : f 0 = 0 := by simp [f]
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hf₀]
      exact (tendsto_rpow_log_pow b).mono_left (nhdsWithin_mono _ fun y hy =>
        lt_of_le_of_ne (mem_Icc.mp hy.1).1 (Ne.symm hy.2))
    · have h₁ : ContinuousAt (fun z : ℝ => z^(1/4 : ℝ)) z :=
        Real.continuousAt_rpow_const _ _ (.inr (by norm_num))
      have h₂ : ContinuousAt (fun z : ℝ => 1/z) z := continuousAt_const.div continuousAt_id hzero
      exact (h₁.mul ((continuousAt_const.add
        (h₂.log (div_ne_zero one_ne_zero hzero))).pow b)).continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image hcont
  exact ⟨max 0 L, le_max_left _ _, fun z hz =>
    (hL (mem_image_of_mem f hz)).trans (le_max_right _ _)⟩

/-- At any fixed physical arity and derivative order, the entire
small-cutoff window admits the same quarter-power loss with a finite
constant. The constant is independent of lab energy and all spectator data. -/
theorem exists_ordinaryDerivative_compensated_bound (A : CollisionData)
    (a b order : ℕ) (hd : 5 ≤ 2+a+(2+b)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → A'.R (2+a+(2+b)) ≤ Real.exp (-2) →
      ∀ (c : Constants) {D : ℝ}, 0 ≤ D →
        ∀ (p : Shell (2+a)) (q : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b)),
          total p = total q → (total p).1 ≤ D → ∀ t ∈ Icc (-1 : ℝ) 1,
            ‖energyNormalizedOrdinaryDerivative A' c (2+a+(2+b)) order t p q i j‖ *
              invariantMass (total p)^(a+b) ≤
                C * c.vertex^((2+a+(2+b) : ℕ)/(2 : ℝ)) *
                  (c.vertex*D)^(((2+a+(2+b) : ℕ) : ℝ)/2-9/4) := by
  obtain ⟨K,hK,hEnv⟩ :=
    exists_norm_energyNormalizedOrdinaryDerivative_bound A (2+a) (2+b) order (by omega) (by omega)
  let d := 2+a+(2+b)
  let j₀ := (d-2)*d+d
  let θ : ℝ := (d : ℝ)/2-9/4
  have hθ : 0 ≤ θ := by
    have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [θ]
    linarith
  obtain ⟨L,hL,hLog⟩ := exists_quarterPowerLog_bound j₀
  let C := K * 2^d * L
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hK (by positivity)) hL
  refine ⟨C,hC,?_⟩
  intro A' hχ hA' c D hD p q i j hcon hE t ht
  let W := energyNormalizedOrdinaryDerivative A' c d order t p q i j
  let m := invariantMass (total p)
  have hBound : 0 ≤ C * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (vertex_pos c).le _))
      (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
  change ‖W‖ * m^(a+b) ≤ C * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ
  by_cases hW : W = 0
  · simpa only [hW,norm_zero,zero_mul] using hBound
  obtain ⟨hNorm,hSupport⟩ := hEnv A' hχ c p q i j hcon hA' t ht
  obtain ⟨hm,hmR⟩ := hSupport hW
  let z := c.vertex*m
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hz₁ : z ≤ 1 := hmR.le.trans ((mul_le_mul_of_nonneg_left hA' (Real.exp_nonneg _)).trans_eq (by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
  have hPrice : K * 2^d * z^(1/4 : ℝ) * (1+Real.log (1/z))^j₀ ≤ C := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLog z ⟨hz.le,hz₁⟩) (mul_nonneg hK (by positivity))
  have hmD : m ≤ D := (mass_le_lab_energy _ (ordinary_total_future_of_mass_pos p hm)).trans hE
  have hPow : z^θ ≤ (c.vertex*D)^θ :=
    Real.rpow_le_rpow hz.le (mul_le_mul_of_nonneg_left hmD (vertex_pos c).le) hθ
  have hdeg : d-4 = a+b := by dsimp only [d]; omega
  refine (mul_le_mul_of_nonneg_right hNorm (pow_nonneg hm.le _)).trans ?_
  rw [← hdeg]
  refine (normalizedOrdinaryEnvelope_mass_budget hK hm c d (by dsimp only [d]; omega) hz₁).trans ?_
  change (K*2^d) * c.vertex^((d : ℝ)/2) * z^((d : ℝ)/2-2) * (1+Real.log (1/z))^j₀ ≤ _
  rw [show (d : ℝ)/2-2 = (1/4 : ℝ) + θ by dsimp only [θ]; ring, Real.rpow_add hz]
  calc
    _ = ((K*2^d)*z^(1/4 : ℝ)*(1+Real.log (1/z))^j₀) * c.vertex^((d : ℝ)/2) * z^θ := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right hPrice (Real.rpow_nonneg (vertex_pos c).le _)) hPow
      (Real.rpow_nonneg hz.le _) (mul_nonneg hC (Real.rpow_nonneg (vertex_pos c).le _))

end QG.Scalar.Scattering
