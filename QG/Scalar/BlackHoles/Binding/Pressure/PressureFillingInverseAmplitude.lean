import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarAmplitude
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInverseSquareCut

/-! An inverse-energy amplitude bound from the real scalar and TT potentials. -/

noncomputable section

open Filter MeasureTheory Metric QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped BigOperators Classical SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingCauchyInverse (sliceOfPotentials)
open private collarPotentialFibre collarPotentialFibre_norm_sq physicalAmplitude_norm_sq
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarAmplitude
open private inverseSquare_integrableOn from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInverseSquareCut
open private schwartz_sq_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInfraredCut

private theorem integrable_inverseSquareFourier (p : Test) :
    Integrable (fun k => ‖k‖⁻¹ ^ 2 * ‖transformSchwartz p k‖ ^ 2) := by
  let f := transformSchwartz p
  let w (k : Space3) := ‖k‖⁻¹ ^ 2 * ‖f k‖ ^ 2
  let B := ball (0 : Space3) 1
  let A := (SchwartzMap.seminorm ℝ 0 0 f) ^ 2
  have hB : MeasurableSet B := measurableSet_ball
  have hw : Measurable w :=
    (continuous_norm.measurable.inv.pow_const _).mul (f.continuous.norm.measurable.pow_const _)
  have hNonneg (k : Space3) : 0 ≤ w k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hLow : IntegrableOn w B := by
    refine ((inverseSquare_integrableOn (R := 1)).mul_const A).mono'
      hw.aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (hNonneg k)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ f k) 2) (sq_nonneg _)
  have hHigh : IntegrableOn w Bᶜ := by
    refine (schwartz_sq_integrable f).integrableOn.mono' hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB.compl] with k hk
    have hk' : 1 ≤ ‖k‖ := by simpa [B, mem_ball, dist_zero_right] using hk
    rw [Real.norm_of_nonneg (hNonneg k)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa only [one_pow] using
        pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg k)) (inv_le_one_of_one_le₀ hk') 2)
  change Integrable w
  simpa using (integrableOn_union.mpr ⟨hLow, hHigh⟩ : IntegrableOn w (B ∪ Bᶜ))

private def inverseAmplitudeMajorant (q p : Test) (Q P : TensorTest) (k : Space3) : ℝ :=
  collarFourierMomentDensity 0 q k + ‖k‖⁻¹ ^ 2 * ‖transformSchwartz p k‖ ^ 2 +
    ∑ i : Axis, ∑ j : Axis,
      (collarFourierMomentDensity 8 (Q i j) k + collarFourierMomentDensity 6 (P i j) k)

private theorem inverseAmplitudeMajorant_pointwise (q p : Test) (Q P : TensorTest)
    {k : Space3} (hk : k ≠ 0) :
    ‖k‖⁻¹ *
      (‖k‖ * ‖(WithLp.toLp 2 (collarPotentialFibre q Q k) : EuclideanSpace ℂ Component)‖ ^ 2 +
        ‖k‖⁻¹ * ‖(WithLp.toLp 2 (collarPotentialFibre p P k) : EuclideanSpace ℂ Component)‖ ^ 2) =
      inverseAmplitudeMajorant q p Q P k := by
  have hkn := norm_ne_zero_iff.mpr hk
  rw [collarPotentialFibre_norm_sq, collarPotentialFibre_norm_sq]
  simp only [inverseAmplitudeMajorant, collarFourierMomentDensity, pow_zero, one_mul]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hkn]
  ring

/-- In physical Lebesgue momentum coordinates, the inverse-energy density of
each component of a real Cauchy amplitude is integrable. For the scalar
position, scalar momentum, TT position and TT momentum potentials, the
respective radial orders in the squared norm bound are zero, minus two,
eight and six. -/
theorem collarCauchyAmplitude_inverseEnergy_le {ℏ : ℝ} (hℏ : 0 < ℏ)
    (q p : Test) (Q P : TensorTest) :
    let z := (sliceOfPotentials q Q, sliceOfPotentials p P)
    (∀ i : Component, Integrable (fun k => ‖k‖⁻¹ * ‖amplitude ℏ z k i‖ ^ 2)) ∧
      (∑ i : Component, ∫ k, ‖k‖⁻¹ * ‖amplitude ℏ z k i‖ ^ 2) ≤
        (2 / (2 * ℏ)) * (collarFourierMoment 0 q +
          (∫ k, ‖k‖⁻¹ ^ 2 * ‖transformSchwartz p k‖ ^ 2) +
          ∑ i : Axis, ∑ j : Axis,
            (collarFourierMoment 8 (Q i j) + collarFourierMoment 6 (P i j))) := by
  intro z
  let density (i : Component) (k : Space3) := ‖k‖⁻¹ * ‖amplitude ℏ z k i‖ ^ (2 : ℕ)
  let tensor (i j : Axis) (k : Space3) :=
    collarFourierMomentDensity 8 (Q i j) k + collarFourierMomentDensity 6 (P i j) k
  have hPos := integrable_collarFourierMomentDensity 0 q
  have hMom := integrable_inverseSquareFourier p
  have hTensor (i j : Axis) : Integrable (tensor i j) :=
    (integrable_collarFourierMomentDensity _ (Q i j)).add (integrable_collarFourierMomentDensity _ (P i j))
  have hRow (i : Axis) : Integrable (fun k => ∑ j, tensor i j k) :=
    integrable_finsetSum _ fun j _ => hTensor i j
  have hTensorSum := integrable_finsetSum Finset.univ fun i _ => hRow i
  have hMajor : Integrable (inverseAmplitudeMajorant q p Q P) := (hPos.add hMom).add hTensorSum
  have hDom : ∀ᵐ k : Space3 ∂volume,
      (∑ i, density i k) ≤ (2 / (2 * ℏ)) * inverseAmplitudeMajorant q p Q P k := by
    have hNonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hNonzero] with k hk
    dsimp [density, z]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (physicalAmplitude_norm_sq hℏ q p Q P hk)
      (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
    rw [mul_left_comm, inverseAmplitudeMajorant_pointwise q p Q P hk]
  have hNonneg (i : Component) (k : Space3) : 0 ≤ density i k :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  have hInt (i : Component) : Integrable (density i) := by
    have hMeas := ((amplitude_valid hℏ z).1 i).aestronglyMeasurable.norm.pow (2 : ℕ)
    refine (hMajor.const_mul (2 / (2 * ℏ))).mono'
      (continuous_norm.measurable.inv.aestronglyMeasurable.mul hMeas) ?_
    filter_upwards [hDom] with k hk
    rw [Real.norm_of_nonneg (hNonneg i k)]
    exact (Finset.single_le_sum (fun j _ => hNonneg j k) (Finset.mem_univ i)).trans hk
  refine ⟨hInt, ?_⟩
  change (∑ i, ∫ k, density i k) ≤ _
  rw [← integral_finsetSum _ fun i _ => hInt i]
  refine (integral_mono_ae (integrable_finsetSum _ fun i _ => hInt i) (hMajor.const_mul _) hDom).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  calc
    _ = (∫ k, collarFourierMomentDensity 0 q k + ‖k‖⁻¹ ^ 2 * ‖transformSchwartz p k‖ ^ 2) +
        (∫ k, ∑ i : Axis, ∑ j : Axis, tensor i j k) :=
      integral_add (hPos.add hMom) hTensorSum
    _ = _ := by
      rw [integral_add hPos hMom, integral_finsetSum _ fun i _ => hRow i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hTensor i j]
      exact Finset.sum_congr rfl fun j _ => integral_add
        (integrable_collarFourierMomentDensity _ (Q i j)) (integrable_collarFourierMomentDensity _ (P i j))

end QG.Scalar.Binding
