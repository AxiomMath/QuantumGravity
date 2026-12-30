import QG.Scalar.Scattering.Collision.Generators.OrdinaryDilation
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergy
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTreeBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Geometry where some logarithmic derivative of the window can contribute. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ}

def ordinaryScaleDerivative (c : Constants) (A : CollisionData) (d k : ℕ) (t : ℝ) :
    BlockLaw := fun r s p q i j =>
  iteratedDeriv k (fun h => ordinaryScale c A d h r s p q i j) t

theorem exists_ordinaryWindow_dilate_ne_zero_of_derivative_ne_zero (A : CollisionData)
    (c : Constants) (d k : ℕ) (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : ordinaryScaleDerivative c A d k t r s p q i j ≠ 0) :
    ∃ τ ∈ Ioo (-2 : ℝ) 2, ordinaryWindow A c (Real.exp τ • p) (Real.exp τ • q) ≠ 0 := by
  by_contra! hz
  have hU : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : (fun τ => ordinaryScale c A d τ r s p q i j) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hU.1 hU.2] with τ hτ
    by_cases hd : r+s = d <;> simp [ordinaryScale, ordinaryBlock, hd, hz τ hτ]
  exact h (by simpa only [ordinaryScaleDerivative, iteratedDeriv_fun_const_zero]
    using he.iteratedDeriv_eq k)

private theorem activeEnergyProduct_smul_nonneg (a : ℝ) (ha : 0 ≤ a) (p : Shell r) :
    activeEnergyProduct (a • p) = a^r * activeEnergyProduct p := by
  simp only [activeEnergyProduct, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A nearby dilated window supplies a boost-uniform energy denominator
and a tree bound at the undilated momenta. -/
theorem exists_tree_and_energy_bounds_of_ordinaryDilation (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
      (i : Spins r) (j : Spins s), total p = total q → A.R (r+s) ≤ Real.exp (-2) →
      ∀ τ ∈ Ioo (-2 : ℝ) 2, ordinaryWindow A c (Real.exp τ • p) (Real.exp τ • q) ≠ 0 →
      let m := invariantMass (total p)
      let z := c.vertex*m
      let L := 1 + Real.log (1/z)
      let b := m / (2*Real.sqrt L)
      0 < m ∧ z < Real.exp 2 * A.R (r+s) ∧ 1 ≤ L ∧
        0 < activeEnergyProduct p ∧ 0 < activeEnergyProduct q ∧
        Real.sqrt (b^(r+s)) ≤
          3^(r+s) * (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q)) ∧
        ‖treeEntry c p q i j‖ ≤ K * c.vertex^(r+s-2) * m^2 * L^((r+s-2)*(r+s)) := by
  obtain ⟨K, hK, htree⟩ := exists_norm_ordinary_tree_bound r s hr hs
  let e := (r+s-2)*(r+s)
  refine ⟨K*3^e, by positivity, ?_⟩
  intro A c p q i j hc hR τ hτ hW m z L b
  let a := Real.exp τ
  have ha : 0 < a := Real.exp_pos τ
  have hmass : invariantMass (total (a • p)) = a*m := by
    rw [total_smul a ha.le, invariantMass_smul a ha.le]
  have hm : 0 < m := by
    have hp := ordinaryWindow_mass_pos A c hr hs _ _ hW
    rw [hmass] at hp
    exact pos_of_mul_pos_right hp ha.le
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hzτ : a*z < A.R (r+s) := by
    have hz' := ordinaryWindow_mass_scale_lt A c _ _ hW
    rw [hmass] at hz'
    convert hz' using 1
    dsimp [z]
    ring
  have hzR : z < Real.exp 2 * A.R (r+s) := by
    have h₁ : Real.exp (-2) * z ≤ a*z :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hτ.1.le) hz.le
    have hlt := h₁.trans_lt hzτ
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos 2)
    rw [← mul_assoc, ← Real.exp_add, show (2 : ℝ)+(-2) = 0 by norm_num, Real.exp_zero,
      one_mul] at hmul
    exact hmul
  have hz₁ : z ≤ 1 := by
    refine hzR.le.trans ?_
    calc
      _ ≤ Real.exp 2 * Real.exp (-2) := mul_le_mul_of_nonneg_left hR (Real.exp_nonneg 2)
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa using hz₁)))
  let J := 1 + Real.log (1 / (c.vertex * (a*m)))
  have hJ : J = L-τ := by
    unfold J
    rw [show c.vertex * (a*m) = a*z by dsimp [z]; ring, one_div,
      Real.log_inv, Real.log_mul ha.ne' hz.ne', show Real.log a = τ from Real.log_exp τ]
    dsimp [L]
    rw [one_div, Real.log_inv]
    ring
  have hJ₀ : 1 ≤ J := by
    have hpos : 0 < c.vertex * (a*m) := mul_pos (vertex_pos c) (mul_pos ha hm)
    have hle : c.vertex * (a*m) ≤ 1 := by
      have he : Real.exp (-2) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
      exact (show c.vertex * (a*m) = a*z by dsimp [z]; ring) ▸ hzτ.le.trans (hR.trans he)
    exact le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa using hle)))
  have hJ₁ : J ≤ 3*L := by rw [hJ]; linarith [hτ.1]
  have hcτ : total (a • p) = total (a • q) := by rw [total_smul a ha.le, total_smul a ha.le, hc]
  have htreeτ := htree A c (a • p) (a • q) i j hcτ hW
  dsimp only at htreeτ
  rw [hmass, treeEntry_dilate c a ha, norm_smul, Real.norm_of_nonneg (sq_nonneg a),
    mul_pow, max_eq_right hJ₀] at htreeτ
  have htree₁ : ‖treeEntry c p q i j‖ ≤ K * c.vertex^(r+s-2) * m^2 * J^e := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    convert htreeτ using 1
    ring
  have htree₂ : ‖treeEntry c p q i j‖ ≤ K*3^e * c.vertex^(r+s-2) * m^2 * L^e := by
    refine htree₁.trans ?_
    calc
      _ ≤ K * c.vertex^(r+s-2) * m^2 * (3*L)^e := by
        have hcv := vertex_pos c
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hJ₀) hJ₁ _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  let B := m/(2*Real.sqrt J)
  have hB : 0 < B := by unfold B; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hden (k : ℕ) (w : Shell k) (hw : ((a*m)/(2*Real.sqrt J))^k ≤ activeEnergyProduct (a • w)) :
      B^k ≤ activeEnergyProduct w := by
    rw [activeEnergyProduct_smul_nonneg a ha.le, mul_div_assoc, mul_pow] at hw
    exact le_of_mul_le_mul_left hw (pow_pos ha k)
  have ⟨hp, hq⟩ := activeEnergyProduct_bounds_of_ordinaryWindow_ne_zero A c hr hs _ _ hW
  rw [hmass] at hp hq
  have hp₀ := hden r p hp
  have hq₀ := hden s q hq
  have hB₃ : b ≤ 3*B := by
    have hroot : Real.sqrt J ≤ 3*Real.sqrt L := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (zero_le_one.trans hJ₀), mul_pow, Real.sq_sqrt (zero_le_one.trans hL)]
      linarith
    have hp₁ : 0 < 2*Real.sqrt L := by positivity
    have hp₂ : 0 < 2*Real.sqrt J := by positivity
    unfold b B
    rw [← mul_div_assoc, div_le_div_iff₀ hp₁ hp₂]
    nlinarith only [mul_le_mul_of_nonneg_left hroot hm.le]
  have hden₂ : Real.sqrt (b^(r+s)) ≤
      3^(r+s) * (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q)) := by
    calc
      _ ≤ Real.sqrt ((3*B)^(r+s)) := Real.sqrt_le_sqrt (pow_le_pow_left₀ hb hB₃ _)
      _ = Real.sqrt (3^(r+s)) * Real.sqrt (B^r * B^s) := by
        rw [mul_pow, Real.sqrt_mul (by positivity), pow_add B]
      _ ≤ _ := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
        · have hn : (1 : ℝ) ≤ 3^(r+s) := one_le_pow₀ (by norm_num)
          have hh : (3 : ℝ)^(r+s) ≤ ((3 : ℝ)^(r+s))^2 := by nlinarith
          simpa only [Real.sqrt_sq (by positivity : 0 ≤ (3 : ℝ)^(r+s))] using Real.sqrt_le_sqrt hh
        · rw [Real.sqrt_mul (pow_nonneg hB.le _)]
          exact mul_le_mul (Real.sqrt_le_sqrt hp₀) (Real.sqrt_le_sqrt hq₀)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨hm, hzR, hL, (pow_pos hB _).trans_le hp₀, (pow_pos hB _).trans_le hq₀,
    hden₂, htree₂⟩

end QG.Scalar.Scattering
