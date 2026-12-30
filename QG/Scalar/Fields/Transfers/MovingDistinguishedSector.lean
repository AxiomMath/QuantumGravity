import QG.Boson.Removal
import QG.Boson.Removal.Normal

/-! Removal of the distinguished leg with the physical measured weight. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private permModes permModes_preserving permModes_apply from QG.Boson.Removal

/-- The distinguished outgoing or incoming leg is kept as a Cartesian
variable with its spin; all other slots keep their ordinary Fock wave. -/
def movingDistinguishedWave {n : ℕ} (w : Space3 → ℝ) (u : Sector (1+n))
    (z : Modes 1 × Modes n) : ℂ :=
  (Real.sqrt (w (z.1.1 0)) : ℂ) * raw u z.1 z.2

private def distinguishedDensity {n : ℕ} (w : Space3 → ℝ) (u : Sector n)
    (i : Fin n) (p : Modes n) : ℝ :=
  w (p.1 i) * ‖u p.1 p.2‖^2

private theorem distinguishedDensity_integrable {n : ℕ} {w : Space3 → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ k, w k ∈ Set.Icc 0 M)
    {u : Sector n} (hu : SymmetricSector u) (i : Fin n) :
    Integrable (distinguishedDensity w u i) (dm n) := by
  let U (p : Modes n) := ‖u p.1 p.2‖^2
  have hU : Integrable U (dm n) := (sector_memLp hu).integrable_norm_pow (by decide)
  refine (hU.const_mul M).mono' ?_ ?_
  · exact ((hw.comp ((measurable_pi_apply i).comp measurable_fst)).aestronglyMeasurable).mul
      ((sector_memLp hu).aestronglyMeasurable.norm.pow 2)
  · filter_upwards with p
    rw [distinguishedDensity, Real.norm_of_nonneg (mul_nonneg (hM _).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM _).2 (sq_nonneg _)

private theorem distinguishedDensity_eq {n : ℕ} (w : Space3 → ℝ) {u : Sector n}
    (hu : SymmetricSector u) (i j : Fin n) :
    (∫ z, distinguishedDensity w u i z ∂dm n) = ∫ z, distinguishedDensity w u j z ∂dm n := by
  classical
  let σ := Equiv.swap i j
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hu' : ∀ᵐ z : Modes n ∂dm n, ∀ k, u (z.1 ∘ σ) (k ∘ σ) = u z.1 k :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hu'] with z hz
  simp only [distinguishedDensity, permModes_apply, Function.comp_apply, hz]
  simp [σ]

private theorem movingDistinguished_pointwise {n : ℕ} {w : Space3 → ℝ}
    (hNonneg : ∀ k, 0 ≤ w k) (u : Sector (1+n)) (p : Modes 1 × Modes n) :
    ‖movingDistinguishedWave w u p‖^2 =
      ((1+n : ℕ) : ℝ) * distinguishedDensity w u (Fin.castAdd n (0 : Fin 1))
        (joinEquiv 1 n p) := by
  have hfac : ((1+n).factorial : ℝ) / n.factorial = ((1+n : ℕ) : ℝ) := by
    rw [Nat.add_comm 1 n, Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
  simp only [movingDistinguishedWave, raw, hfac, norm_mul, Complex.norm_real, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hNonneg _),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(1+n : ℕ)), distinguishedDensity, joinEquiv_apply,
    Removal.join, Fin.append_left]
  ring

/-- On each occupation the squared norm of the removed distinguished
leg is exactly the measured additive energy of the full original
sector. The Bose factor is supplied by the original removal map. -/
theorem movingDistinguished_sector_norm {n : ℕ} {w : Space3 → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ k, w k ∈ Set.Icc 0 M)
    {u : Sector (1+n)} (hu : SymmetricSector u) :
    MemLp (movingDistinguishedWave w u) 2 ((dm 1).prod (dm n)) ∧
      (∫ p, ‖movingDistinguishedWave w u p‖^2 ∂(dm 1).prod (dm n)) =
        ∫ p : Modes (1+n), (∑ i, w (p.1 i)) * ‖u p.1 p.2‖^2 ∂dm (1+n) := by
  let μ := (dm 1).prod (dm n)
  let J := joinEquiv 1 n
  let j := Fin.castAdd n (0 : Fin 1)
  have hJ : MeasurePreserving J μ (dm (1+n)) := by
    simpa only [J, μ, funext (joinEquiv_apply (d := 1) (n := n)), Function.uncurry_def] using
      join_preserving 1 n
  have hMeas : AEStronglyMeasurable (movingDistinguishedWave w u) μ := by
    have h₁ : Measurable (fun p : Modes 1 × Modes n => (Real.sqrt (w (p.1.1 0)) : ℂ)) :=
      (Real.continuous_sqrt.measurable.comp (hw.comp ((measurable_pi_apply 0).comp
        (measurable_fst.comp measurable_fst)))).complex_ofReal
    have h₂ : AEStronglyMeasurable (fun p : Modes 1 × Modes n => raw u p.1 p.2) μ := by
      simpa only [raw, J, Function.comp_apply, joinEquiv_apply] using
        (((sector_memLp hu).comp_measurePreserving hJ).const_mul
        (Real.sqrt (((1+n).factorial : ℝ) / n.factorial) : ℂ)).aestronglyMeasurable
    exact h₁.aestronglyMeasurable.mul h₂
  have hSq := movingDistinguished_pointwise (fun k => (hM k).1) u
  have hInt (i : Fin (1+n)) := distinguishedDensity_integrable hw hM hu i
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).mpr ?_, ?_⟩
  · simp_rw [hSq]
    exact (hJ.integrable_comp_of_integrable (hInt j)).const_mul _
  · simp_rw [hSq]
    rw [integral_const_mul,hJ.integral_comp']
    calc
      _ = ∑ i : Fin (1+n), ∫ p, distinguishedDensity w u i p ∂dm (1+n) := by
        simp_rw [distinguishedDensity_eq w hu _ j]
        simp [nsmul_eq_mul]
      _ = _ := by
        rw [← integral_finsetSum _ (fun i _ => hInt i)]
        apply integral_congr_ae
        filter_upwards with p
        exact (Finset.sum_mul _ _ _).symm

end QG.Scalar.Fields
