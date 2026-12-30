import QG.Scalar.Scattering.Collision.Angular.PairSpinSchur
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyPairing
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! The low-mass gain in the pair Schur integrals pays for the energy weight
used by the occupation estimate. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem pairScale_le_totalEnergy (c : Constants) (P : Four) (hP : P ∈ futureCone) :
    min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar)) ≤
      Real.sqrt (c.G / c.hbar) * P.1 := by
  have hm := invariantMass_pos_of_future P hP
  have he : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hle : invariantMass P ≤ P.1 := by
    apply (sq_le_sq₀ hm.le he.le).mp
    rw [invariantMass_sq_of_future P hP]
    exact sub_le_self _ (sq_nonneg _)
  refine (min_le_right _ _).trans ?_
  rw [show c.G * invariantMass P^2 / c.hbar = (c.G / c.hbar) * invariantMass P^2 by ring,
    Real.sqrt_mul (div_nonneg c.gravity.le c.quantum.le), Real.sqrt_sq hm.le]
  exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)

theorem lintegral_enorm_div_energy_le {F : Angle → ℂ} (hF : Measurable F)
    {E C B l : ℝ} (hE : 0 < E) (hC : 0 ≤ C) (hle : l ≤ B * E)
    (hrow : (∫⁻ b, ‖F b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C * l)) :
    (∫⁻ b, ‖F b / (E : ℂ)‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C * B) := by
  have hnorm (z : ℂ) : ‖z / (E : ℂ)‖ₑ = ENNReal.ofReal E⁻¹ * ‖z‖ₑ := by
    rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hE.le, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hE.le), ofReal_norm]
  simp_rw [hnorm]
  rw [lintegral_const_mul'' _ hF.enorm.aemeasurable]
  refine (show ENNReal.ofReal E⁻¹ * _ ≤ ENNReal.ofReal E⁻¹ * ENNReal.ofReal (C * l) from
    mul_le_mul' le_rfl hrow).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hE.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * (l / E) := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left ((div_le_iff₀ hE).mpr hle) hC

private theorem pairFibreSchurBound_energyNormalized_of_scale (c : Constants)
    (M : KernelRS 2 2) (D : ℝ)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j))
    (hs : ∀ i j, ∃ S : ℝ, 0 ≤ S ∧ ∀ P ∈ futureCone, P.1 ≤ D → ∀ a : Angle,
      let l := min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))
      (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo)
        ≤ ENNReal.ofReal (S * l) ∧
      (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo)
        ≤ ENNReal.ofReal (S * l)) :
    PairFibreSchurBound (pairEnergyNormalizedKernel M) D := by
  intro i j
  obtain ⟨S, hS, hbound⟩ := hs i j
  let B := Real.sqrt (c.G / c.hbar)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨S * B, mul_nonneg hS hB, fun P hP hD a => ?_⟩
  let p := boostedRestPair P
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hp (b : Angle) : total (p b) = P := total_boostedRestPair P hP b
  have hmeas : Measurable p := by
    have h := measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
    simpa only [Function.comp_def, p] using h
  have hr : Measurable (fun b => M (p a) (p b) i j) :=
    by
      have h := ((hm i j).comp (measurable_prodMk_left (x := p a))).comp hmeas
      simpa only [Function.comp_def] using h
  have hc : Measurable (fun b => M (p b) (p a) i j) :=
    by
      have h := ((hm i j).comp (measurable_prodMk_right (y := p a))).comp hmeas
      simpa only [Function.comp_def] using h
  obtain ⟨hrow, hcol⟩ := hbound P hP hD a
  let l := min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))
  have hle : l ≤ B * P.1 := pairScale_le_totalEnergy c P hP
  constructor
  · change (∫⁻ b, ‖M (p a) (p b) i j / ((total (p a)).1 : ℂ)‖ₑ ∂phaseTwo) ≤
      ENNReal.ofReal (S * B)
    simp only [hp a]
    exact lintegral_enorm_div_energy_le (F := fun b => M (p a) (p b) i j) hr hE hS hle hrow
  · change (∫⁻ b, ‖M (p b) (p a) i j / ((total (p b)).1 : ℂ)‖ₑ ∂phaseTwo) ≤
      ENNReal.ofReal (S * B)
    simp only [hp]
    exact lintegral_enorm_div_energy_le (F := fun b => M (p b) (p a) i j) hc hE hS hle hcol

/-- The scalar estimates and one invariant weighted tree bound supply the
energy-normalized Schur hypothesis at the canonical fixed-energy lifting band. -/
theorem pairFibreSchurBound_energyNormalized_of_tree (A : CollisionData) (c : Constants)
    (adjusted : Bool) (D : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (htree : ∀ P ∈ futureCone, P.1 ≤ D → ∀ (a b : Angle) (i j : Spins 2),
      pairFraction a b * ‖treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤
        C * (c.G * invariantMass P ^ 2 / c.hbar)) :
    PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c adjusted)) D := by
  refine pairFibreSchurBound_energyNormalized_of_scale c _ D (measurable_pairKernel A c adjusted) ?_
  intro i j
  by_cases h : allScalar i ∧ allScalar j
  · obtain ⟨S, hS, hs⟩ := scalar_pairKernel_fibre_rows_scale A c adjusted i j h.1 h.2
    exact ⟨S, hS, fun P hP _ a => hs P hP a⟩
  obtain ⟨S, hS, hs⟩ := pairKernel_nonscalar_schur_of_tree_scale A c hC
  exact ⟨S, hS, fun P hP hD a => hs P hP (htree P hP hD) adjusted i j h a⟩

end QG.Scalar.Scattering
