import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeEnvelope
import QG.Scalar.Scattering.Collision.Generators.OrdinaryMassBudget
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand

/-! Small mass reserve for a compensated active ordinary derivative. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-- For each active arity of degree at least five and each derivative
order, the dimensionless mass ceiling absorbs the logarithmic loss
with any prescribed positive coefficient. The energy bound is uniform
on the local unit dilation interval. -/
theorem exists_ordinaryDerivative_compensated_massReserve (A : CollisionData)
    (a b k : ℕ) (hd : 5 ≤ 2+a+(2+b)) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ R ≤ Real.exp (-2) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → A'.R (2+a+(2+b)) ≤ R →
      ∀ (c : Constants) {D : ℝ}, 0 ≤ D →
        ∀ (p : Shell (2+a)) (q : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b)),
          total p = total q → (total p).1 ≤ D → ∀ t ∈ Icc (-1 : ℝ) 1,
            ‖energyNormalizedOrdinaryDerivative A' c (2+a+(2+b)) k t p q i j‖ *
              invariantMass (total p)^(a+b) ≤
                η * c.vertex^((2+a+(2+b) : ℕ)/ (2 : ℝ)) *
                  (c.vertex*D)^(((2+a+(2+b) : ℕ) : ℝ)/2 - 9/4) := by
  obtain ⟨K,hK,hEnv⟩ :=
    exists_norm_energyNormalizedOrdinaryDerivative_bound A (2+a) (2+b) k (by omega) (by omega)
  let d := 2+a+(2+b)
  let ℓ (z : ℝ) := 1 + Real.log (1/z)
  let j₀ := (d-2)*d+d
  let θ : ℝ := (d : ℝ)/2 - 9/4
  have hθ : 0 ≤ θ := by
    have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [θ]
    linarith
  have hsmall := (tendsto_rpow_log_pow j₀).const_mul (K*2^d)
  rw [mul_zero] at hsmall
  have hevent : ∀ᶠ z : ℝ in 𝓝[>] 0, (K*2^d) * z^(1/4 : ℝ) * (ℓ z)^j₀ < η := by
    filter_upwards [hsmall.eventually (gt_mem_nhds hη)] with z hz
    simpa only [ℓ,mul_assoc] using hz
  obtain ⟨ε,hε,hεB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  let R := Real.exp (-2) * min 1 ε
  have hR : R ≤ Real.exp (-2) := by
    dsimp only [R]; exact mul_le_of_le_one_right (Real.exp_nonneg _) (min_le_left _ _)
  refine ⟨R, mul_pos (Real.exp_pos _) (lt_min zero_lt_one hε), hR, ?_⟩
  intro A' hχ hA' c D hD p q i j hcon hE t ht
  let W := energyNormalizedOrdinaryDerivative A' c d k t p q i j
  let m := invariantMass (total p)
  have hBound : 0 ≤ η * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ :=
    mul_nonneg (mul_nonneg hη.le (Real.rpow_nonneg (vertex_pos c).le _))
      (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
  change ‖W‖ * m^(a+b) ≤ η * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ
  by_cases hW : W = 0
  · simpa only [hW,norm_zero,zero_mul] using hBound
  obtain ⟨hNorm,hMassR⟩ := hEnv A' hχ c p q i j hcon (hA'.trans hR) t ht
  obtain ⟨hm,hmR⟩ := hMassR hW
  let z := c.vertex*m
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hzR : z < min 1 ε := by
    refine hmR.trans_le ((mul_le_mul_of_nonneg_left hA' (Real.exp_nonneg _)).trans_eq ?_)
    dsimp only [R]
    rw [← mul_assoc, ← Real.exp_add, show (2 : ℝ)+(-2) = 0 by norm_num, Real.exp_zero, one_mul]
  have hz1 : z ≤ 1 := hzR.le.trans (min_le_left _ _)
  have hzε : z < ε := hzR.trans_le (min_le_right _ _)
  have hPrice : (K*2^d) * z^(1/4 : ℝ) * (ℓ z)^j₀ ≤ η := (hεB ⟨hz,hzε⟩).le
  have hmD : m ≤ D := (mass_le_lab_energy _ (ordinary_total_future_of_mass_pos p hm)).trans hE
  have hPow : z^θ ≤ (c.vertex*D)^θ :=
    Real.rpow_le_rpow hz.le (mul_le_mul_of_nonneg_left hmD (vertex_pos c).le) hθ
  have hdeg : d-4 = a+b := by dsimp only [d]; omega
  refine (mul_le_mul_of_nonneg_right hNorm (pow_nonneg hm.le _)).trans ?_
  rw [← hdeg]
  refine (normalizedOrdinaryEnvelope_mass_budget hK hm c d (by dsimp only [d]; omega) hz1).trans ?_
  change (K*2^d) * c.vertex^((d : ℝ)/2) * z^((d : ℝ)/2-2) * (ℓ z)^j₀ ≤ _
  rw [show (d : ℝ)/2-2 = (1/4 : ℝ) + θ by dsimp only [θ]; ring, Real.rpow_add hz]
  calc
    _ = ((K*2^d)*z^(1/4 : ℝ)*(ℓ z)^j₀) * c.vertex^((d : ℝ)/2) * z^θ := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right hPrice (Real.rpow_nonneg (vertex_pos c).le _)) hPow
      (Real.rpow_nonneg hz.le _) (mul_nonneg hη.le (Real.rpow_nonneg (vertex_pos c).le _))

end QG.Scalar.Scattering
