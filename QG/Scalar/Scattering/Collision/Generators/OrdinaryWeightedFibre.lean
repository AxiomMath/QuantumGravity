import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergy
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTreeBound
import QG.Scalar.Scattering.Radial.OccupationLogMass
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable

/-! Absolute row and column bounds on the fixed-total ordinary phase space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

def energyNormalizedOrdinary {r s : ℕ} (A : CollisionData) (c : Constants) : KernelRS r s :=
  fun p q i j => ordinaryBlock A c p q i j /
    (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ)

theorem measurable_energyNormalizedOrdinary {r s : ℕ} (A : CollisionData) (c : Constants)
    (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s => energyNormalizedOrdinary A c z.1 z.2 i j) := by
  apply (measurable_ordinaryBlock A c i j).div
  have h := Real.continuous_sqrt.comp (continuous_activeEnergyProduct (r := r))
  have h' := Real.continuous_sqrt.comp (continuous_activeEnergyProduct (r := s))
  exact Complex.measurable_ofReal.comp ((h.comp continuous_fst).mul (h'.comp continuous_snd)).measurable

theorem ordinaryBlock_eq_energyNormalized_mul {r s : ℕ} (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) :
    ordinaryBlock A c p q i j = energyNormalizedOrdinary A c p q i j *
      (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ) := by
  by_cases hW : ordinaryWindow A c p q = 0
  · simp [energyNormalizedOrdinary, ordinaryBlock, hW]
  have hn := ordinaryWindow_legs_ne_zero A c hr hs p q hW
  have hp := Real.sqrt_pos.mpr (activeEnergyProduct_pos p hn.1)
  have hq := Real.sqrt_pos.mpr (activeEnergyProduct_pos q hn.2)
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hp hq).ne')).symm

/-- The normalized pointwise envelope before multiplying by either fibre volume. -/
def normalizedOrdinaryEnvelope (K : ℝ) (c : Constants) (d : ℕ) (m : ℝ) : ℝ :=
  let L := 1 + Real.log (1 / (c.vertex * m))
  K * c.vertex^(d-2) * m^2 * (max 1 L)^((d-2)*d) / Real.sqrt ((m / (2 * Real.sqrt L))^d)

theorem normalizedOrdinaryEnvelope_nonneg {K : ℝ} (hK : 0 ≤ K) (c : Constants) (d : ℕ) (m : ℝ) :
    0 ≤ normalizedOrdinaryEnvelope K c d m := by
  have hv := vertex_pos c
  have hL : 0 ≤ max 1 (1 + Real.log (1 / (c.vertex * m))) := zero_le_one.trans (le_max_left _ _)
  unfold normalizedOrdinaryEnvelope
  positivity

theorem exists_norm_energyNormalizedOrdinary_bound (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
      (i : Spins r) (j : Spins s), total p = total q →
      ‖energyNormalizedOrdinary A c p q i j‖ ≤
        normalizedOrdinaryEnvelope K c (r+s) (invariantMass (total p)) := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_ordinaryBlock_bound r s hr hs
  refine ⟨K, hK, fun A c p q i j hP => ?_⟩
  let m := invariantMass (total p)
  let L := 1 + Real.log (1 / (c.vertex * m))
  let b := m / (2 * Real.sqrt L)
  by_cases hW : ordinaryWindow A c p q = 0
  · simpa only [energyNormalizedOrdinary, ordinaryBlock, hW, Complex.ofReal_zero,
      zero_mul, zero_div, norm_zero] using normalizedOrdinaryEnvelope_nonneg hK c (r+s) m
  have hm : 0 < m := ordinaryWindow_mass_pos A c hr hs p q hW
  have hL : 0 < L := by
    have hB : {(Sum.inl (⟨0, by omega⟩ : Fin r) : PairIndex r s),
        Sum.inr (⟨0, by omega⟩ : Fin s)} ∈ internal (PairIndex r s) := by
      simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.card_pair Sum.inl_ne_inr, PairIndex, Fintype.card_sum, Fintype.card_fin]
      omega
    exact (ordinaryWindow_transfer_pos A c p q hW _ hB).1
  have hb : 0 < b := by unfold b; positivity
  have hW₁ := activeEnergyProduct_bounds_of_ordinaryWindow_ne_zero A c hr hs p q hW
  have hden : Real.sqrt (b^(r+s)) ≤
      Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) := by
    rw [pow_add, Real.sqrt_mul (pow_nonneg hb.le _)]
    exact mul_le_mul (Real.sqrt_le_sqrt hW₁.1) (Real.sqrt_le_sqrt hW₁.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB : 0 < Real.sqrt (b^(r+s)) := Real.sqrt_pos.mpr (pow_pos hb _)
  rw [energyNormalizedOrdinary, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  change _ ≤ _ / Real.sqrt (b^(r+s))
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hB hden).trans
    (div_le_div_of_nonneg_right (hbound A c p q i j hP) hB.le)

/-- The mass of the conditional fibre with (2+n) legs has exact degree (2n). -/
theorem occupationFibreMeasure_univ_eq (n : ℕ) {P : Four} (hP : P ∈ futureCone) :
    occupationFibreMeasure n P univ =
      ENNReal.ofReal (invariantMass P^(2*n)) * occupationRestMeasure n univ := by
  have hone : Measurable (fun _ : Shell (2+n) => (1 : ℝ≥0∞)) := measurable_const
  calc
    _ = ∫⁻ _ : Shell (2+n), (1 : ℝ≥0∞) ∂occupationFibreMeasure n P := lintegral_one.symm
    _ = occupationFibreIntegral n P (fun _ => 1) := lintegral_occupationFibreMeasure n P hone
    _ = _ := by
      rw [occupationFibreIntegral_shellAt n P hP hone,
        ← lintegral_occupationRestMeasure n hone]
      simp

/-- The row has the outgoing fibre volume, of degree (2s-4), while the column
has the incoming fibre volume, of degree (2r-4). Neither contains spectators. -/
theorem exists_energyNormalizedOrdinary_fibre_rows (a b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (c : Constants) (P : Four)
      (_hP : P ∈ futureCone) (p : Shell (2+a)) (q : Shell (2+b))
      (i : Spins (2+a)) (j : Spins (2+b)), total p = P → total q = P →
      let m := invariantMass P
      let E := ENNReal.ofReal (normalizedOrdinaryEnvelope K c (2+a+(2+b)) m)
      (∫⁻ Q, ‖energyNormalizedOrdinary A c p Q i j‖ₑ ∂occupationFibreMeasure b P) ≤
        E * ENNReal.ofReal (m^(2*b)) * occupationRestMeasure b univ ∧
      (∫⁻ Q, ‖energyNormalizedOrdinary A c Q q i j‖ₑ ∂occupationFibreMeasure a P) ≤
        E * ENNReal.ofReal (m^(2*a)) * occupationRestMeasure a univ := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_energyNormalizedOrdinary_bound (2+a) (2+b) (by omega) (by omega)
  refine ⟨K, hK, fun A c P hP p q i j hp hq => ?_⟩
  dsimp only
  constructor
  · calc
      _ ≤ ∫⁻ _ : Shell (2+b), ENNReal.ofReal (normalizedOrdinaryEnvelope K c (2+a+(2+b))
            (invariantMass P)) ∂occupationFibreMeasure b P := by
        apply lintegral_mono_ae
        filter_upwards [ae_occupationFibreMeasure_total b P] with Q hQ
        rw [← ofReal_norm, ← hp]
        exact ENNReal.ofReal_le_ofReal (hbound A c p Q i j (hp.trans hQ.symm))
      _ = _ := by rw [lintegral_const, occupationFibreMeasure_univ_eq b hP, mul_assoc]
  · calc
      _ ≤ ∫⁻ _ : Shell (2+a), ENNReal.ofReal (normalizedOrdinaryEnvelope K c (2+a+(2+b))
            (invariantMass P)) ∂occupationFibreMeasure a P := by
        apply lintegral_mono_ae
        filter_upwards [ae_occupationFibreMeasure_total a P] with Q hQ
        rw [← ofReal_norm, ← hQ]
        exact ENNReal.ofReal_le_ofReal (hbound A c Q q i j (hQ.trans hq.symm))
      _ = _ := by rw [lintegral_const, occupationFibreMeasure_univ_eq a hP, mul_assoc]

end QG.Scalar.Scattering
