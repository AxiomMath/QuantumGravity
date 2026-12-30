import QG.Scalar.Geometry.Dirichlet.RateExpansion

/-! The first finite-jet derivative in value and first-gradient coordinates. -/

noncomputable section
open Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

def rateEntryVariation (c : Constants) (H : DensityValues) (l : AuxiliarySlot)
    (i j : RateIndex) : ℝ :=
  deriv (fun t : ℝ => rateEntry c (H.shiftBy (valuesOfJet (unitJet (.inl l))) t) i j) 0

def rateGradientEntry (l : AuxiliarySlot × Axis) (i : RateIndex) : ℝ :=
  (ratesOfJet (unitJet (.inr l))).entry i

private theorem values_shift_zero (H J : DensityValues) : H.shiftBy J 0 = H := by
  cases H
  simp [DensityValues.shiftBy]

private theorem rates_shift_zero (D J : DensityRates) : D.shiftBy J 0 = D := by
  cases D
  simp [DensityRates.shiftBy]

private theorem values_gradient_shift (H : DensityValues) (l : AuxiliarySlot × Axis) (t : ℝ) :
    H.shiftBy (valuesOfJet (unitJet (.inr l))) t = H := by
  cases H
  simp [DensityValues.shiftBy, valuesOfJet, unitJet]
  ext i j
  simp [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]

private theorem rates_value_shift (D : DensityRates) (l : AuxiliarySlot) (t : ℝ) :
    D.shiftBy (ratesOfJet (unitJet (.inl l))) t = D := by
  cases D
  simp [DensityRates.shiftBy, ratesOfJet, unitJet]
  ext i j
  simp [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]

private theorem densityAtJet_line (c : Constants) (H : DensityValues) (D : DensityRates)
    (b : AuxiliaryJetSpace) (t : ℝ) :
    densityAtJet c H D (t • b) = densityRatePair c (H.shiftBy (valuesOfJet b) t)
      (D.shiftBy (ratesOfJet b) t) (D.shiftBy (ratesOfJet b) t) := by
  unfold densityAtJet
  rw [show t • b = t • b + (0 : ℝ) • (0 : AuxiliaryJetSpace) by simp]
  rw [valuesOfJet_shiftBy, ratesOfJet_shiftBy, values_shift_zero, rates_shift_zero]

private theorem rateEntryVariation_hasDerivAt (c : Constants) (H : DensityValues)
    (hp : 0 < H.metric.det) (l : AuxiliarySlot) (i j : RateIndex) :
    HasDerivAt (fun t : ℝ => rateEntry c (H.shiftBy (valuesOfJet (unitJet (.inl l))) t) i j)
      (rateEntryVariation c H l i j) 0 := by
  let V := valuesOfJet (unitJet (.inl l))
  have hH : DensityValuesSmoothAt (fun t : ℝ => H.shiftBy V t) 1 0 := by
    constructor
    · intro k s
      simp only [DensityValues.shiftBy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [DensityValues.shiftBy]
      fun_prop
    · intro k
      simp only [DensityValues.shiftBy]
      fun_prop
  have hD (k : RateIndex) : DensityRatesSmoothAt (fun _ : ℝ => rateBasis k) 1 0 := by
    constructor <;> intros <;> exact contDiffAt_const
  have h := densityRatePair_smooth c hH (hD i) (hD j) (by simpa only [values_shift_zero] using hp)
  exact h.differentiableAt_one.hasDerivAt

private theorem fderiv_eq_line (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (b : AuxiliaryJetSpace) :
    fderiv ℝ (densityAtJet c H D) 0 b =
      deriv (fun t : ℝ => densityAtJet c H D (t • b)) 0 := by
  have h := densityAtJet_smooth c H D 0 (n := 1) (by simpa only [zeroJet_metric] using hp)
  have hline : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const b
  exact (h.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv.symm

private theorem densityJet_first_value (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (l : AuxiliarySlot) :
    fderiv ℝ (densityAtJet c H D) 0 (unitJet (.inl l)) =
      ∑ i, ∑ j, rateEntryVariation c H l i j * D.entry i * D.entry j := by
  rw [fderiv_eq_line c H D hp]
  simp only [densityAtJet_line, rates_value_shift]
  simp_rw [densityRatePair_expand]
  have h (i j : RateIndex) : HasDerivAt
      (fun t : ℝ => rateEntry c (H.shiftBy (valuesOfJet (unitJet (.inl l))) t) i j * D.entry i * D.entry j)
      (rateEntryVariation c H l i j * D.entry i * D.entry j) 0 :=
    ((rateEntryVariation_hasDerivAt c H hp l i j).mul_const _).mul_const _
  have hs (i : RateIndex) : HasDerivAt
      (fun t : ℝ => ∑ j, rateEntry c (H.shiftBy (valuesOfJet (unitJet (.inl l))) t) i j * D.entry i * D.entry j)
      (∑ j, rateEntryVariation c H l i j * D.entry i * D.entry j) 0 :=
    HasDerivAt.fun_sum fun j _ => h i j
  exact (HasDerivAt.fun_sum fun i _ => hs i).deriv

private theorem deriv_quadratic_zero (u v w : ℝ) :
    deriv (fun t : ℝ => u + t * v + t^2 * w) 0 = v := by
  have hc := (hasDerivAt_id' (0 : ℝ)).mul_const v
  have hq := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const w
  have h := (hc.const_add u).add hq
  change HasDerivAt (fun t : ℝ => u + t * v + t^2 * w) _ _ at h
  simpa only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero] using h.deriv

private theorem densityJet_first_gradient (c : Constants) (H : DensityValues) (D : DensityRates)
    (hp : 0 < H.metric.det) (l : AuxiliarySlot × Axis) :
    fderiv ℝ (densityAtJet c H D) 0 (unitJet (.inr l)) =
      ∑ i, ∑ j, rateEntry c H i j *
        (rateGradientEntry l i * D.entry j + D.entry i * rateGradientEntry l j) := by
  let T := ratesOfJet (unitJet (.inr l))
  let L := densityRatePair c H T D + densityRatePair c H D T
  have hpoly (t : ℝ) : densityAtJet c H D (t • unitJet (.inr l)) =
      densityRatePair c H D D + t * L + t^2 * densityRatePair c H T T := by
    rw [densityAtJet_line, values_gradient_shift]
    simp only [densityRatePair_affine_left, densityRatePair_affine_right, T, L]
    ring
  rw [fderiv_eq_line c H D hp, funext hpoly, deriv_quadratic_zero]
  unfold L
  rw [densityRatePair_expand c H T D, densityRatePair_expand c H D T]
  simp only [← Finset.sum_add_distrib, mul_add, rateGradientEntry, T]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem densityJet_first_expand (c : Constants) (H : DensityValues) (D : DensityRates)
    (b : AuxiliaryJetSpace) (hp : 0 < H.metric.det) :
    fderiv ℝ (densityAtJet c H D) 0 b =
      (∑ l : AuxiliarySlot, ∑ i, ∑ j, rateEntryVariation c H l i j * D.entry i * D.entry j * b (.inl l)) +
      (∑ l : AuxiliarySlot × Axis, ∑ i, ∑ j, rateEntry c H i j *
        (rateGradientEntry l i * D.entry j + D.entry i * rateGradientEntry l j) * b (.inr l)) := by
  have hbasis : b = ∑ k, b k • unitJet k := pi_single_expand b
  let F := fderiv ℝ (densityAtJet c H D) 0
  change F b = _
  calc
    F b = F (∑ k, b k • unitJet k) := congrArg F hbasis
    _ = ∑ k, b k * F (unitJet k) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := ?_
  rw [Fintype.sum_sum_type]
  dsimp only [F]
  simp only [densityJet_first_value c H D hp, densityJet_first_gradient c H D hp, Finset.mul_sum]
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end QG.Scalar.Geometry
