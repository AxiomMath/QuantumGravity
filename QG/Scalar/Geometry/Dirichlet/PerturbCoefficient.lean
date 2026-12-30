import QG.Scalar.Geometry.Dirichlet.PerturbRateAlgebra
import QG.Scalar.Geometry.Dirichlet.PerturbAction

/-! Homogeneity of the local mixed coefficients, according to the slots differentiated. -/

noncomputable section
open Matrix Filter
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

private theorem mixed_line_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u d : E) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (t • u + s • d)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) 0 u d := by
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hlim : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hu.continuousAt.tendsto
  have hInner : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (t • u + s • d))
      (fderiv ℝ f (t • u) d) 0 := by
    filter_upwards [hlim.eventually (hf.eventually (by simp))] with t ht
    have hs : HasDerivAt (fun s : ℝ => t • u + s • d) d 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (t • u)
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
  have hF : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hOuter : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • u) d)
      (fderiv ℝ (fderiv ℝ f) 0 u d) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).clm_apply (hasDerivAt_const 0 d)
  exact (hOuter.congr_of_eventuallyEq (hInner.mono fun _ ht => ht.deriv)).deriv

def unitJet (i : AuxiliaryJet) : AuxiliaryJetSpace := Pi.single i 1

private theorem values_grad_shift (H : DensityValues) (i : AuxiliarySlot × Axis) (t : ℝ) :
    H.shiftBy (valuesOfJet (unitJet (.inr i))) t = H := by
  cases H
  simp [DensityValues.shiftBy, valuesOfJet, unitJet]
  ext i j
  simp [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]

private theorem rates_val_shift (D : DensityRates) (i : AuxiliarySlot) (t : ℝ) :
    D.shiftBy (ratesOfJet (unitJet (.inl i))) t = D := by
  cases D
  simp [DensityRates.shiftBy, ratesOfJet, unitJet]
  ext i j
  simp [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]

def zeroRates : DensityRates := ⟨0,0,0,0,0,0⟩
def scaleRates (t : ℝ) (D : DensityRates) : DensityRates := zeroRates.shiftBy D t

private theorem pair_zero_left (c : Constants) (H : DensityValues) (D : DensityRates) :
    densityRatePair c H zeroRates D = 0 := by
  simp [densityRatePair, zeroRates, connectionOfRates, connectionPair, connFlux,
    metricLieOfRates, dot3]

private theorem pair_zero_right (c : Constants) (H : DensityValues) (D : DensityRates) :
    densityRatePair c H D zeroRates = 0 := by
  simp [densityRatePair, zeroRates, connectionOfRates, connectionPair, connFlux, dot3]

theorem pair_scale_left (c : Constants) (H : DensityValues) (D R : DensityRates) (t : ℝ) :
    densityRatePair c H (scaleRates t D) R = t * densityRatePair c H D R := by
  rw [scaleRates, densityRatePair_affine_left, pair_zero_left, zero_add]

theorem pair_scale_right (c : Constants) (H : DensityValues) (D R : DensityRates) (t : ℝ) :
    densityRatePair c H D (scaleRates t R) = t * densityRatePair c H D R := by
  rw [scaleRates, densityRatePair_affine_right, pair_zero_right, zero_add]

theorem zeroJet_metric (H : DensityValues) :
    (H.shiftBy (valuesOfJet 0) 1).metric = H.metric := by
  simp [DensityValues.shiftBy, valuesOfJet]
  ext i j
  simp [Matrix.of_apply]

theorem coefficient_eq_mixed (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (i j : AuxiliaryJet) :
    densityJetCoefficient c H D i j =
      deriv (fun t : ℝ => deriv (fun s : ℝ =>
        densityAtJet c H D (t • unitJet i + s • unitJet j)) 0) 0 := by
  have h := densityAtJet_smooth c H D 0 (n := 2) (by simpa only [zeroJet_metric] using hp)
  exact (mixed_line_derivatives h (unitJet i) (unitJet j)).symm

theorem densityJetCoefficient_symm (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (i j : AuxiliaryJet) :
    densityJetCoefficient c H D i j = densityJetCoefficient c H D j i := by
  have h := densityAtJet_smooth c H D 0 (n := 2) (by simpa only [zeroJet_metric] using hp)
  exact h.isSymmSndFDerivAt (by norm_num) _ _

private theorem deriv_scalar_quadratic_at_zero (a b d : ℝ) :
    deriv (fun s : ℝ => a + s*b + s^2*d) 0 = b := by
  have h₁ := (hasDerivAt_id' (0 : ℝ)).mul_const b
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const d
  have h := (h₁.const_add a).add h₂
  change HasDerivAt (fun s : ℝ => a + s*b + s^2*d) _ _ at h
  simpa only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero] using h.deriv

/-- The value/value coefficients are homogeneous of degree two in the rates. -/
theorem densityJetCoefficient_val_val_scale (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (i j : AuxiliarySlot) (q : ℝ) :
    densityJetCoefficient c H (scaleRates q D) (.inl i) (.inl j) =
      q^2 * densityJetCoefficient c H D (.inl i) (.inl j) := by
  simp only [coefficient_eq_mixed c H _ hp, densityAtJet, valuesOfJet_shiftBy, ratesOfJet_shiftBy,
    rates_val_shift, pair_scale_left, pair_scale_right]
  simp only [← mul_assoc, ← pow_two, deriv_const_mul_field]

/-- The value/gradient coefficients are homogeneous of degree one in the rates. -/
theorem densityJetCoefficient_val_grad_formula (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (i : AuxiliarySlot) (j : AuxiliarySlot × Axis) :
    densityJetCoefficient c H D (.inl i) (.inr j) =
      deriv (fun t : ℝ =>
        let Ht := H.shiftBy (valuesOfJet (unitJet (.inl i))) t
        let R := ratesOfJet (unitJet (.inr j))
        densityRatePair c Ht D R + densityRatePair c Ht R D) 0 := by
  rw [coefficient_eq_mixed c H D hp]
  congr 1
  funext t
  let Ht := H.shiftBy (valuesOfJet (unitJet (.inl i))) t
  let R := ratesOfJet (unitJet (.inr j))
  have he : (fun s : ℝ => densityAtJet c H D (t • unitJet (.inl i) + s • unitJet (.inr j))) =
      fun s : ℝ => densityRatePair c Ht D D +
        s * (densityRatePair c Ht D R + densityRatePair c Ht R D) +
        s^2 * densityRatePair c Ht R R := by
    funext s
    simp only [densityAtJet, valuesOfJet_shiftBy, ratesOfJet_shiftBy, rates_val_shift,
      values_grad_shift, densityRatePair_affine_left, densityRatePair_affine_right, Ht, R]
    ring
  rw [he, deriv_scalar_quadratic_at_zero]

theorem densityJetCoefficient_val_grad_scale (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (i : AuxiliarySlot) (j : AuxiliarySlot × Axis) (q : ℝ) :
    densityJetCoefficient c H (scaleRates q D) (.inl i) (.inr j) =
      q * densityJetCoefficient c H D (.inl i) (.inr j) := by
  simp only [densityJetCoefficient_val_grad_formula c H _ hp, pair_scale_left, pair_scale_right,
    ← mul_add, deriv_const_mul_field]

/-- The gradient/gradient coefficients depend only on the undifferentiated fields. -/
theorem densityJetCoefficient_grad_grad_formula (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (i j : AuxiliarySlot × Axis) :
    densityJetCoefficient c H D (.inr i) (.inr j) =
      let R := ratesOfJet (unitJet (.inr i))
      let S := ratesOfJet (unitJet (.inr j))
      densityRatePair c H R S + densityRatePair c H S R := by
  rw [coefficient_eq_mixed c H D hp]
  have he (t : ℝ) :
      deriv (fun s : ℝ => densityAtJet c H D (t • unitJet (.inr i) + s • unitJet (.inr j))) 0 =
        let R := ratesOfJet (unitJet (.inr i))
        let S := ratesOfJet (unitJet (.inr j))
        densityRatePair c H D S + densityRatePair c H S D +
          (densityRatePair c H R S + densityRatePair c H S R) * t := by
    simp only [densityAtJet, valuesOfJet_shiftBy, ratesOfJet_shiftBy, values_grad_shift]
    let R := ratesOfJet (unitJet (.inr i))
    let S := ratesOfJet (unitJet (.inr j))
    let Dt := D.shiftBy R t
    have h' : (fun s : ℝ => densityRatePair c H (Dt.shiftBy S s) (Dt.shiftBy S s)) =
        fun s : ℝ => densityRatePair c H Dt Dt +
          s * (densityRatePair c H Dt S + densityRatePair c H S Dt) +
          s^2 * densityRatePair c H S S := by
      funext s
      simp only [densityRatePair_affine_left, densityRatePair_affine_right]
      ring
    rw [h', deriv_scalar_quadratic_at_zero]
    dsimp only [Dt]
    rw [densityRatePair_affine_left, densityRatePair_affine_right]
    ring
  simp only [he, add_comm (densityRatePair c H D _ + densityRatePair c H _ D), deriv_add_const,
    deriv_const_mul_id]

end QG.Scalar.Geometry
