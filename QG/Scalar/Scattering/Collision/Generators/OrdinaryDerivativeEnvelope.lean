import QG.Scalar.Scattering.Collision.Generators.OrdinaryCutoffDerivatives
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable
import QG.Scalar.Scattering.Collision.Generators.OrdinaryWeightedFibre

/-! The compensated pointwise envelope for logarithmic derivatives. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ}

def energyNormalizedOrdinaryDerivative (A : CollisionData) (c : Constants) (d k : ℕ) (t : ℝ) :
    KernelRS r s :=
  fun p q i j => ordinaryScaleDerivative c A d k t r s p q i j /
    (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ)

theorem measurable_energyNormalizedOrdinaryDerivative (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (d k : ℕ) (t : ℝ) (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s =>
      energyNormalizedOrdinaryDerivative A c d k t z.1 z.2 i j) := by
  apply ((measurable_ordinaryScaleDerivative A c hr hs d k i j).comp
    (measurable_const.prodMk measurable_id)).div
  have hp := Real.continuous_sqrt.comp (continuous_activeEnergyProduct (r := r))
  have hq := Real.continuous_sqrt.comp (continuous_activeEnergyProduct (r := s))
  exact Complex.measurable_ofReal.comp ((hp.comp continuous_fst).mul (hq.comp continuous_snd)).measurable

theorem ordinaryScaleDerivative_eq_normalized_mul (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (d k : ℕ) (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) (hcon : total p = total q)
    (hR : A.R (r+s) ≤ Real.exp (-2)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ordinaryScaleDerivative c A d k t r s p q i j =
      energyNormalizedOrdinaryDerivative A c d k t p q i j *
        (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ) := by
  by_cases h : ordinaryScaleDerivative c A d k t r s p q i j = 0
  · simp [energyNormalizedOrdinaryDerivative, h]
  · obtain ⟨τ, hτ, hW⟩ := exists_ordinaryWindow_dilate_ne_zero_of_derivative_ne_zero A c d k p q i j ht h
    obtain ⟨K, _, hK⟩ := exists_tree_and_energy_bounds_of_ordinaryDilation r s hr hs
    obtain ⟨_, _, _, hp, hq, _, _⟩ := hK A c p q i j hcon hR τ hτ hW
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq)).ne')).symm

theorem energyNormalizedOrdinaryDerivative_eq_zero_of_degree_ne
    (A : CollisionData) (c : Constants) (d k : ℕ) (t : ℝ)
    (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) (h : r+s ≠ d) :
    energyNormalizedOrdinaryDerivative A c d k t p q i j = 0 := by
  simp [energyNormalizedOrdinaryDerivative, ordinaryScaleDerivative, ordinaryScale, h]

/-- A cutoff derivative carries the same mass envelope as the undifferentiated
ordinary kernel, with a degree and derivative dependent constant. -/
theorem exists_norm_energyNormalizedOrdinaryDerivative_bound
    (A : CollisionData) (r s k : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A' : CollisionData), A'.χ = A.χ →
      ∀ (c : Constants) (p : Shell r) (q : Shell s)
      (i : Spins r) (j : Spins s), total p = total q → A'.R (r+s) ≤ Real.exp (-2) →
      ∀ t ∈ Icc (-1 : ℝ) 1,
      let m := invariantMass (total p)
      ‖energyNormalizedOrdinaryDerivative A' c (r+s) k t p q i j‖ ≤
        normalizedOrdinaryEnvelope K c (r+s) m ∧
      (energyNormalizedOrdinaryDerivative A' c (r+s) k t p q i j ≠ 0 →
        0 < m ∧ c.vertex*m < Real.exp 2 * A'.R (r+s)) := by
  obtain ⟨J, hJ, hcut⟩ := exists_bound_iteratedDeriv_ordinaryDilationFactor A r s k
  obtain ⟨K, hK, hgeom⟩ := exists_tree_and_energy_bounds_of_ordinaryDilation r s hr hs
  refine ⟨3^(r+s)*J*K, by positivity, ?_⟩
  intro A' hχ c p q i j hcon hR t ht m
  by_cases h : ordinaryScaleDerivative c A' (r+s) k t r s p q i j = 0
  · simp only [energyNormalizedOrdinaryDerivative, h, zero_div, norm_zero, ne_eq,
      not_true_eq_false, false_implies, and_true]
    exact normalizedOrdinaryEnvelope_nonneg (by positivity) _ _ _
  · obtain ⟨τ, hτ, hW⟩ := exists_ordinaryWindow_dilate_ne_zero_of_derivative_ne_zero
      A' c (r+s) k p q i j ht h
    obtain ⟨hm, hzR, hL, hp, hq, hden, htree⟩ := hgeom A' c p q i j hcon hR τ hτ hW
    refine ⟨?_, fun _ => ⟨hm, hzR⟩⟩
    let L := 1 + Real.log (1 / (c.vertex*m))
    let E := Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q)
    let b := m / (2*Real.sqrt L)
    have hv := vertex_pos c
    have hE : 0 < E := mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq)
    have hb : 0 < b := by
      have hL₀ : 0 < L := zero_lt_one.trans_le hL
      unfold b
      positivity
    have hfact (a : ℕ) : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
    have hF : 1 ≤ Real.sqrt ((s.factorial : ℝ)*r.factorial) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (hfact s) (hfact r))
    have hf : ‖treeEntry c p q i j / (Real.sqrt (s.factorial*r.factorial : ℝ) : ℝ)‖ ≤
        ‖treeEntry c p q i j‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_self (norm_nonneg _) hF
    have he : ordinaryScaleDerivative c A' (r+s) k t r s p q i j =
        iteratedDeriv k (ordinaryDilationFactor A' c p q) t •
          (treeEntry c p q i j / (Real.sqrt (s.factorial*r.factorial : ℝ) : ℝ)) := by
      unfold ordinaryScaleDerivative
      simp only [ordinaryScale_eq_dilation A' c p q i j hm, ← Complex.real_smul]
      exact iteratedDeriv_smul_const (contDiff_ordinaryDilationFactor A' c p q k).contDiffAt _
    have hnorm : ‖ordinaryScaleDerivative c A' (r+s) k t r s p q i j‖ ≤
        J * (K * c.vertex^(r+s-2) * m^2 * L^((r+s-2)*(r+s))) := by
      rw [he, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcut A' hχ c p q hcon hm t ht) (hf.trans htree) (norm_nonneg _) hJ
    unfold energyNormalizedOrdinaryDerivative normalizedOrdinaryEnvelope
    change ‖ordinaryScaleDerivative c A' (r+s) k t r s p q i j / (E : ℂ)‖ ≤
      (3^(r+s)*J*K) * c.vertex^(r+s-2) * m^2 * (max 1 L)^((r+s-2)*(r+s)) /
        Real.sqrt (b^(r+s))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hE.le, max_eq_right hL,
      div_le_div_iff₀ hE (Real.sqrt_pos.mpr (pow_pos hb _))]
    calc
      _ ≤ (J * (K * c.vertex^(r+s-2) * m^2 * L^((r+s-2)*(r+s)))) * (3^(r+s)*E) :=
        mul_le_mul hnorm hden (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring

end QG.Scalar.Scattering
