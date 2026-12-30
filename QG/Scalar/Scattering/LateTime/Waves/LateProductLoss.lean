import QG.Scalar.Scattering.LateTime.Waves.LateRegularInverse

/-! Uniform polynomial price for the regular inverse, the opening and
the chronological expansion. The price multiplying the Taylor error
is independent of the incident Lipschitz bound. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering

/-- Cost of correcting each regular leg before cutting the product. -/
def lateProductCost (n k : ℕ) := lateInverseCost k * n + (15*n+2*lateColourCost k)

theorem late_product_loss {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {P G A B F J : ℝ} (hP : 0 ≤ P) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hJ : 0 ≤ J) :
    ∃ C ≥ (0 : ℝ), ∀ {δ D η τ : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 1 ≤ D → 0 ≤ η → 0 ≤ τ →
      let U := (P+1)*D/δ^lateInverseCost k
      let V := U^n/δ^(15*n+2*lateColourCost k)
      let L := D^n/δ^lateProductCost n k
      B*U^n/δ^(15*n+2*lateColourCost k) ≤ C*D^n/δ^lateProductCost n k ∧
      A*(G*τ + U*η/δ^15 + τ) + F*(V*η + G*τ + τ) +
        J*(B*U^n/δ^(15*n+2*lateColourCost k))*η ≤ C*(L*η + τ) := by
  let M := (P+1)^n
  let H := M+G+1
  have hM : 0 ≤ M := by unfold M; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  let C := B*M + ((A+F)*H + J*B*M)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro δ D η τ hδ hD hη hτ U V L
  have hδ₀ := hδ.1
  have hD₀ := zero_lt_one.trans_le hD
  have hU : 1 ≤ U :=
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ P+1) hD).trans
      (le_div_self (by positivity) (by positivity) (pow_le_one₀ hδ.1.le hδ.2))
  have hL : 0 ≤ L := by unfold L; positivity
  have hVL : V = M*L := by
    dsimp only [V,U,M,L,lateProductCost]
    rw [div_pow, mul_pow, ← pow_mul δ, pow_add δ (lateInverseCost k * n), div_div,
      mul_div_assoc]
  have hB' : B*U^n/δ^(15*n+2*lateColourCost k) = B*M*L := by
    rw [mul_div_assoc, show U^n/δ^(15*n+2*lateColourCost k) = M*L from hVL, mul_assoc]
  have hUV : U/δ^15 ≤ V := div_le_div₀ (by positivity [zero_le_one.trans hU])
    (le_self_pow₀ hU (by omega)) (by positivity)
    (pow_le_pow_of_le_one hδ₀.le hδ.2 (by omega))
  have hprice : V*η + G*τ + τ ≤ H*(L*η + τ) := by
    rw [hVL,mul_assoc M,add_assoc,← add_one_mul,mul_add H]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by unfold H; linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by unfold H; linarith) hτ)
  have hprice' : G*τ + U*η/δ^15 + τ ≤ H*(L*η + τ) := by
    rw [add_comm (G*τ), ← div_mul_eq_mul_div]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hUV hη) le_rfl) le_rfl).trans hprice
  rw [hB',mul_div_assoc C]
  refine ⟨mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hL, ?_⟩
  calc
    _ ≤ A*(H*(L*η+τ)) + F*(H*(L*η+τ)) + J*B*M*(L*η+τ) := by
      apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprice' hA)
        (mul_le_mul_of_nonneg_left hprice hF))
      rw [show J*(B*M*L)*η = J*B*M*(L*η) by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hτ) (by positivity)
    _ = ((A+F)*H + J*B*M)*(L*η+τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end QG.Scalar.Scattering
