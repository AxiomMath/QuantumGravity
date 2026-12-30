import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
import QG.Scalar.Scattering.Radial.Injections

/-! The correlated marker as a unit copy-false scalar occupation on the
physical momentum law, with the original Jacobian half-density. -/

noncomputable section

open MeasureTheory Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections
open private markerRelativeMeasurable from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker

private def markerJacobian (c : Constants) : ℝ :=
  c.length ^ Module.finrank ℝ (Shell 3)

private theorem markerLength_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)

private theorem markerJacobian_pos (c : Constants) : 0 < markerJacobian c :=
  pow_pos (markerLength_pos c) _

private def markerPhysicalValue (c : Constants) (a ρ : ℝ) (k : Shell 3) : ℝ :=
  Real.sqrt (markerJacobian c) * oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (c.length • k)

/-- The all-scalar coefficient of the physical three-leg marker. -/
def oneDateMarkerPhysical (c : Constants) (a ρ : ℝ) : Sector 3 :=
  fun k σ => if σ = fun _ => sc then (markerPhysicalValue c a ρ k : ℂ) else 0

/-- The scalar factor of the physical marker on a fixed total-momentum
fibre. The change from dimensionless momenta contributes the fixed
half-density. -/
def oneDateMarkerPhysicalEnvelope (c : Constants) (a ρ : ℝ) (q : Space3) : ℝ :=
  Real.sqrt (markerJacobian c) * oneDateMarkerEnvelope ρ q / Real.sqrt (oneDateMarkerMass a q)

theorem oneDateMarkerPhysical_factor (c : Constants) (a ρ : ℝ) (k : Shell 3) :
    oneDateMarkerPhysical c a ρ k (fun _ => sc) =
      ((∏ i, Body.marker a false (frequency c (k i))) *
        oneDateMarkerPhysicalEnvelope c a ρ (c.length • ∑ i, k i) : ℝ) := by
  simp only [oneDateMarkerPhysical, ite_true, markerPhysicalValue, oneDateMarkerPhysicalEnvelope,
    oneDateMarkerWave_formula, Pi.smul_apply, ← Finset.smul_sum, norm_smul,
    Real.norm_of_nonneg (markerLength_pos c).le, frequency]
  congr 1
  ring

private theorem markerPhysicalValue_sq (c : Constants) (a ρ : ℝ) (k : Shell 3) :
    markerPhysicalValue c a ρ k ^ 2 =
      markerJacobian c * oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (c.length • k) ^ 2 := by
  rw [markerPhysicalValue, mul_pow, Real.sq_sqrt (markerJacobian_pos c).le]

/-- On nonzero coefficients the envelope reads the literal dimensionless
total of the physical momenta, and all three legs are in the original
copy-false marker bumps. -/
theorem oneDateMarkerPhysical_support (c : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) {k : Shell 3} {σ : Spins 3}
    (h : oneDateMarkerPhysical c a ρ k σ ≠ 0) :
    σ = (fun _ => sc) ∧ ‖c.length • ∑ i, k i‖ < ρ ∧
      ∀ i, Body.marker a false (frequency c (k i)) ≠ 0 := by
  have hs : σ = fun _ => sc := by
    by_contra! he
    exact h (ite_eq_right he)
  have hv : oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (c.length • k) ≠ 0 := by
    intro he
    exact h (by simp [oneDateMarkerPhysical, hs, markerPhysicalValue, he])
  refine ⟨hs, ?_, ?_⟩
  · simpa only [Pi.smul_apply, Finset.smul_sum] using
      (oneDateMarkerWave_unit ha hρ hw).2.2.1 (c.length • k) hv
  · intro i he
    have he' : Body.marker a false ‖(c.length • k : Shell 3) i‖ = 0 := by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (markerLength_pos c).le, frequency]
        using he
    apply hv
    rw [oneDateMarkerWave_formula, Finset.prod_eq_zero (Finset.mem_univ i) he', mul_zero, zero_div]

private theorem markerPhysicalValue_unit (c : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    Integrable (fun k => markerPhysicalValue c a ρ k ^ 2) ∧
      (∫ k, markerPhysicalValue c a ρ k ^ 2) = 1 := by
  have h := oneDateMarkerWave_unit ha hρ hw
  have hc := markerLength_pos c
  simp only [markerPhysicalValue_sq]
  refine ⟨(h.1.comp_smul hc.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun k => oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k ^ 2) c.length
    (hR := hc.le), smul_eq_mul, h.2.1, mul_one]
  exact mul_inv_cancel₀ (markerJacobian_pos c).ne'

/-- The physical marker is a normalized symmetric sector in the original
three-momentum Lebesgue and finite spin law. -/
theorem oneDateMarkerPhysical_unit (c : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    SymmetricSector (oneDateMarkerPhysical c a ρ) ∧
      sectorInner (oneDateMarkerPhysical c a ρ) (oneDateMarkerPhysical c a ρ) = 1 := by
  let g := markerPhysicalValue c a ρ
  obtain ⟨hgi, hgu⟩ := markerPhysicalValue_unit c ha hρ hw
  have hgM : Measurable g := by
    unfold g markerPhysicalValue oneDateMarkerWave
    have hq : Measurable (oneDateMarkerEnvelope ρ) :=
      (QG.Scalar.Binding.PressureFillingMomentumBump.momentumBump_smooth ρ).continuous.measurable.div_const _
    have hC := oneDateMarkerChart.measurable.comp (measurable_const_smul c.length)
    exact (((hq.comp (measurable_fst.comp hC)).mul
      ((markerRelativeMeasurable a).comp hC))).const_mul _
  have hgLp : MemLp (fun k => (g k : ℂ)) 2 volume := by
    have hMeas : Measurable (fun k => (g k : ℂ)) := Complex.continuous_ofReal.measurable.comp hgM
    apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hgi
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro σ
    by_cases hs : σ = fun _ => sc
    · simpa only [oneDateMarkerPhysical, ite_eq_left hs] using hgLp
    · simpa only [oneDateMarkerPhysical, ite_eq_right hs] using
        (MemLp.zero' : MemLp (fun _ : Shell 3 => (0 : ℂ)) 2 volume)
  · intro π
    apply Eventually.of_forall
    intro k σ
    have hs : (σ ∘ π = fun _ => sc) ↔ σ = (fun _ => sc) := by
      constructor
      · intro he
        funext i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun he (π.symm i)
      · rintro rfl
        rfl
    have hp : markerPhysicalValue c a ρ (k ∘ π) = markerPhysicalValue c a ρ k := by
      unfold markerPhysicalValue
      exact congrArg (Real.sqrt (markerJacobian c) * ·)
        (oneDateMarkerWave_perm a (oneDateMarkerEnvelope ρ) (c.length • k) π)
    simp only [oneDateMarkerPhysical, hs, hp]
  · apply Eventually.of_forall
    intro k σ j
    have hzero (i l : Axis) : oneDateMarkerPhysical c a ρ k (Function.update σ j (tt i l)) = 0 := by
      apply ite_eq_right
      intro he
      have hj := congrFun he j
      rw [Function.update_self] at hj
      cases hj
    simp only [Screen, hzero, Finset.sum_const_zero, mul_zero, implies_true, and_self]
  · have hsum (k : Shell 3) :
        (∑ σ : Spins 3, conj (oneDateMarkerPhysical c a ρ k σ) *
          oneDateMarkerPhysical c a ρ k σ) = (g k ^ 2 : ℝ) := by
      rw [Finset.sum_eq_single (fun _ => sc)]
      · simp [oneDateMarkerPhysical, g, pow_two]
      · intro σ _ hs
        simp [oneDateMarkerPhysical, hs]
      · simp
    simp_rw [sectorInner, hsum]
    change (∫ k, Complex.ofRealCLM (g k ^ 2)) = 1
    rw [Complex.ofRealCLM.integral_comp_comm hgi, hgu, Complex.ofRealCLM_apply, Complex.ofReal_one]

/-- The same coefficient is realized by a unit vector of the original
Fock Hilbert space, with only the three-particle sector occupied. -/
theorem oneDateMarkerPhysical_exists {c : Constants} (x : Realized c) {a ρ : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    ∃ v : x.H.E, ‖v‖ = 1 ∧
      (x.F.wave 3 v =ᵐ[volume] oneDateMarkerPhysical c a ρ) ∧
      ∀ m, 3 ≠ m → x.F.wave m v =ᵐ[volume] 0 := by
  obtain ⟨hSym, hNorm⟩ := oneDateMarkerPhysical_unit c ha hρ hw
  obtain ⟨v, hv, hOther⟩ := exists_singleOccupation x hSym
  refine ⟨v, ?_, hv, hOther⟩
  have hSum := x.F.inner v v
  have hZero (m : ℕ) (hm : m ≠ 3) : sectorInner (x.F.wave m v) (x.F.wave m v) = 0 := by
    rw [QG.Boson.sectorInner_congr (hOther m hm.symm) (hOther m hm.symm)]
    simp [sectorInner]
  have hMain := (QG.Boson.sectorInner_congr hv hv).trans hNorm
  have hOne : HasSum (fun m => sectorInner (x.F.wave m v) (x.F.wave m v)) 1 := by
    simpa only [hMain] using hasSum_single (b := 3) hZero
  have he := congrArg Complex.re (hSum.unique hOne)
  rw [inner_self_eq_norm_sq_to_K] at he
  change ((‖v‖ : ℂ) ^ 2).re = 1 at he
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)

/-- The prescribed `a ^ (-1 + τ)` total-momentum radius lies inside the
original copy-false guard and the positivity region of the fibre mass. -/
theorem oneDateMarkerRadius_eventually {τ : ℝ} (hτ : τ ≤ 1 / 8) :
    ∀ᶠ a : ℝ in atTop, 0 < a ∧ 0 < a ^ (-1 + τ) ∧
      a ^ (-1 + τ) ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹ ∧
      a ^ (-1 + τ) ≤ a ^ (-7 / 8 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < 1 / 4 - τ by linarith)).eventually_ge_atTop 20] with a ha hlarge
  have hp : 0 < a := zero_lt_one.trans_le ha
  refine ⟨hp, Real.rpow_pos_of_pos hp _, ?_, Real.rpow_le_rpow_of_exponent_le ha (by linarith)⟩
  rw [← one_div, le_div_iff₀ (show 0 < 20 * a ^ (3 / 4 : ℝ) by positivity)]
  calc
    _ = 20 * a ^ (-(1 / 4 - τ)) := by
      rw [← mul_assoc, mul_comm (a ^ (-1 + τ)) 20, mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ 1 := by
      rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hp _)]
      exact hlarge

end QG.Scalar.Laboratory
