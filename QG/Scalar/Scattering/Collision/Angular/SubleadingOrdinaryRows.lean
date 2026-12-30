import QG.Scalar.Scattering.Collision.Generators.OrdinaryWeightedFibre
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

/-! Summable ordinary scalar-input rows on the fixed-total rest fibres. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

private def subleadingOrdinaryVolume (n : ℕ) : ℝ :=
  Real.sqrt ((occupationRestMeasure n univ).toReal)

private theorem subleadingOrdinaryRow_of_bound {P : Four} {n : ℕ} (hP : P ∈ futureCone)
    {F : Shell (2+n) → ℂ} {E : ℝ}
    (hF : ∀ᵐ q ∂occupationFibreMeasure n P, ‖F q‖ ≤ E) :
    (∫⁻ q, ‖F q‖ₑ ^ 2 ∂occupationFibreMeasure n P) ≤
      ENNReal.ofReal ((E * invariantMass P ^ n * subleadingOrdinaryVolume n) ^ 2) := by
  let m := invariantMass P
  have hm := (invariantMass_pos_of_future P hP).le
  calc
    _ ≤ ∫⁻ _ : Shell (2+n), ENNReal.ofReal (E ^ 2) ∂occupationFibreMeasure n P := by
      apply lintegral_mono_ae
      filter_upwards [hF] with q hq
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hq 2)
    _ = _ := by
      rw [lintegral_const, occupationFibreMeasure_univ_eq n hP,
        ← ENNReal.ofReal_toReal (measure_ne_top (occupationRestMeasure n) univ),
        ← ENNReal.ofReal_mul (pow_nonneg hm _), ← ENNReal.ofReal_mul (sq_nonneg E)]
      congr 1
      change E ^ 2 * (m ^ (2*n) * (occupationRestMeasure n univ).toReal) =
        (E * m ^ n * subleadingOrdinaryVolume n) ^ 2
      rw [mul_pow, mul_pow, subleadingOrdinaryVolume, Real.sq_sqrt ENNReal.toReal_nonneg,
        ← pow_mul, mul_comm n 2, mul_assoc]

private theorem subleadingOrdinaryBlock_norm_le_tree (A : CollisionData) (c : Constants) (n : ℕ)
    (p : Shell 2) (q : Shell (2+n)) (i : Spins 2) (j : Spins (2+n)) :
    ‖ordinaryBlock A c p q i j‖ ≤ ‖treeEntry c p q i j‖ := by
  have hfact (k : ℕ) : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hden : 1 ≤ Real.sqrt ((Nat.factorial (2+n) : ℝ) * (Nat.factorial 2 : ℝ)) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (hfact _) (hfact _))
  rw [ordinaryBlock, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hden).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (abs_ordinaryWindow_le_one A c p q) (norm_nonneg _))

/-- A single choice of degree ceilings gives an (o(ξ)) bound for the
sum of outgoing (L^2) row bounds, including the spin multiplicities. -/
theorem exists_subleadingOrdinaryRows (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
          ∀ (ξ : ℝ) (hξ : 0 < ξ), let P := physicalRestCentre c ⟨ξ,hξ⟩
            ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
              Summable (fun n => (Fintype.card (Spins (2+n)) : ℝ) * B n) ∧
              (∑' n, (Fintype.card (Spins (2+n)) : ℝ) * B n) ≤ ξ * L ξ ∧
              ∀ n > 0, ∀ (i : Spins 2) (j : Spins (2+n)),
                ∀ᵐ p ∂occupationFibreMeasure 0 P,
                  (∫⁻ q, ‖ordinaryBlock A c p q i j‖ₑ ^ 2 ∂occupationFibreMeasure n P) ≤
                    ENNReal.ofReal ((B n)^2) := by
  choose K hK hTree using fun n : ℕ =>
    exists_norm_ordinary_rest_tree_bound 2 (2+n) (by omega) (by omega)
  let spins (n : ℕ) : ℝ := Fintype.card (Spins (2+n))
  have hspins (n : ℕ) : 0 < spins n := by
    let : Nonempty (Spins (2+n)) := ⟨fun _ => sc⟩
    change (0 : ℝ) < (Fintype.card (Spins (2+n)) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Spins (2+n)))
  let C (d : ℕ) := spins (d-4) * K (d-4) * subleadingOrdinaryVolume (d-4)
  let b (d : ℕ) := (d-2)*d
  obtain ⟨R, -, hR, hRcap, hsmall⟩ :=
    exists_ordinary_mass_ceilings C (fun d => min (cap d) 1) b
      (fun d => lt_min (hcap d) zero_lt_one)
  refine ⟨R, hR, fun d => (hRcap d).trans (min_le_left _ _), ?_⟩
  intro c A hA
  let g (n : ℕ) : ℝ := Real.exp (-(n : ℝ))
  have hgsum : Summable g := by
    have hg (n : ℕ) : g n = Real.exp (-1) ^ n := by
      change Real.exp (-(n : ℝ)) = _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).congr fun n => (hg n).symm
  let H := (∑' n, g n) * (c.vertex * c.mass) ^ (5 / 2 : ℝ)
  have hH : 0 ≤ H := mul_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) (Real.rpow_nonneg (by
    positivity [vertex_pos c, planck_pos c]) _)
  let L (ξ : ℝ) := H * ξ ^ (1 / 4 : ℝ)
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp : Tendsto (fun ξ : ℝ => ξ ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1/4 : ℝ) (.inr (by norm_num))).continuousWithinAt
          (s := Ioi 0)
    simpa only [L, mul_zero] using hp.const_mul H
  refine ⟨L, fun ξ hξ => mul_nonneg hH (Real.rpow_nonneg hξ.le _), hL, ?_⟩
  intro ξ hξ P
  let m := c.mass * Real.sqrt ξ
  let z := c.vertex * m
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hP : (P : Four) = (m, 0) := rfl
  have hmass : invariantMass P = m := by rw [hP, invariantMass_rest m hm.le]
  let B (n : ℕ) := g n * z ^ (5 / 2 : ℝ) / spins n
  have hB (n : ℕ) : 0 ≤ B n :=
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hz.le _)) (hspins _).le
  have hBspins (n : ℕ) : spins n * B n = g n * z ^ (5 / 2 : ℝ) := by
    unfold B
    exact mul_div_cancel₀ _ (hspins n).ne'
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · change Summable (fun n => spins n * B n)
    simp_rw [hBspins]
    exact hgsum.mul_right _
  · change (∑' n, spins n * B n) ≤ ξ * L ξ
    simp_rw [hBspins]
    rw [tsum_mul_right]
    have hzpow : z ^ (5 / 2 : ℝ) = (c.vertex * c.mass) ^ (5 / 2 : ℝ) * (ξ * ξ ^ (1 / 4 : ℝ)) := by
      rw [show z = (c.vertex * c.mass) * Real.sqrt ξ by unfold z m; ring,
        Real.mul_rpow (mul_nonneg (vertex_pos c).le (planck_pos c).le) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hξ.le,
        show (1/2 : ℝ) * (5/2) = 1 + 1/4 by norm_num, Real.rpow_add hξ, Real.rpow_one]
    rw [hzpow]
    unfold L H
    exact le_of_eq (by ring)
  intro n hn i j
  let d := 2 + (2+n)
  let ℓ := 1 + Real.log (1 / z)
  let E := if z < R d then K n * c.vertex ^ (d-2) * m ^ 2 * ℓ ^ b d else 0
  have hd : d-4 = n := by dsimp [d]; omega
  have hd' : d-2 = 2+n := by dsimp [d]; omega
  have hlog (hzR : z < R d) : 1 ≤ ℓ := by
    have hz₁ : z ≤ 1 := hzR.le.trans ((hRcap d).trans (min_le_right _ _))
    exact le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hz).2 (by simpa using hz₁)))
  have hE : 0 ≤ E := by
    unfold E
    split
    · rename_i h
      exact mul_nonneg (mul_nonneg (mul_nonneg (hK n)
        (pow_nonneg (vertex_pos c).le _)) (sq_nonneg _))
        (pow_nonneg (zero_le_one.trans (hlog h)) _)
    · exact le_rfl
  have hBudget : E * m ^ n * subleadingOrdinaryVolume n ≤ B n := by
    by_cases hzR : z < R d
    · have hz₁ : z ≤ 1 := hzR.le.trans ((hRcap d).trans (min_le_right _ _))
      have hpow : z ^ (d-2) ≤ z ^ (1 / 4 : ℝ) * z ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hz]
        refine Real.rpow_le_rpow_of_exponent_ge hz hz₁ ?_
        have hdeg : (3 : ℝ) ≤ (↑(d-2) : ℝ) := by exact_mod_cast (show 3 ≤ d-2 by omega)
        linarith
      have hdecay : Real.exp (-(d : ℝ)^3) ≤ g n := by
        apply Real.exp_le_exp.mpr
        have hnd : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show n ≤ d by omega)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        linarith [hnd.trans (le_self_pow₀ hd1 (by decide : (3 : ℕ) ≠ 0))]
      have hC : 0 ≤ C d := by
        exact mul_nonneg (mul_nonneg (hspins _).le (hK _)) (Real.sqrt_nonneg _)
      have hEeq : (E * m ^ n * subleadingOrdinaryVolume n) * spins n =
          C d * z ^ (d-2) * ℓ ^ b d := by
        simp only [E, ite_eq_left hzR]
        unfold C z
        rw [hd, mul_pow, hd', pow_add]
        ring
      apply (le_div_iff₀ (hspins n)).mpr
      rw [hEeq]
      calc
        _ ≤ (C d * (z ^ (1/4 : ℝ) * z ^ (5/2 : ℝ))) * ℓ ^ b d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
            (pow_nonneg (zero_le_one.trans (hlog hzR)) _)
        _ = (C d * z ^ (1/4 : ℝ) * ℓ ^ b d) * z ^ (5/2 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hsmall d z hz hzR).trans hdecay)
          (Real.rpow_nonneg hz.le _)
    · simpa only [E, ite_eq_right hzR, zero_mul] using hB n
  filter_upwards [ae_occupationFibreMeasure_total 0 P] with p hp
  have hF : ∀ᵐ q ∂occupationFibreMeasure n P, ‖ordinaryBlock A c p q i j‖ ≤ E := by
    filter_upwards [ae_occupationFibreMeasure_total n P] with q hq
    by_cases hW : ordinaryWindow A c p q = 0
    · simpa only [ordinaryBlock, hW, Complex.ofReal_zero, zero_mul, zero_div, norm_zero] using hE
    have hzR : z < R d := by
      have hlt := ordinaryWindow_mass_scale_lt A c p q hW
      rw [hp, hmass] at hlt
      exact hlt.trans_le (hA d)
    have ht := hTree n A c p q i j m hm (hp.trans hP) (hq.trans hP) hW
    change ‖treeEntry c p q i j‖ ≤ K n * c.vertex ^ (d-2) * m ^ 2 * (max 1 ℓ) ^ b d at ht
    exact (subleadingOrdinaryBlock_norm_le_tree A c n p q i j).trans (by
      simpa only [E, ite_eq_left hzR, max_eq_right (hlog hzR)] using ht)
  refine (subleadingOrdinaryRow_of_bound P.property hF).trans ?_
  rw [hmass]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg hE (pow_nonneg hm.le _)) (Real.sqrt_nonneg _)) hBudget 2)

end QG.Scalar.Scattering
