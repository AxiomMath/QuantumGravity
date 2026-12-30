import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairMass
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter

/-! The mixed annular norm sum and transfer of a multiplier between its inputs. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private outer_taper_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The sum of products of tapered norms over the incident annuli. -/
def orbitPairCost (j : ℕ) (z u : Amp) : ℝ :=
  ∑ t : Index j, normAmp (weightAmp (pairTaper t) z) * normAmp (weightAmp (pairTaper t) u)

theorem orbit_pair_cost_nonneg (j : ℕ) (z u : Amp) : 0 ≤ orbitPairCost j z u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem orbit_pair_cost_symm (j : ℕ) (z u : Amp) : orbitPairCost j z u = orbitPairCost j u z :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem orbit_pair_cost_bound (j : ℕ) {z u : Amp} (hz : Amplitude z) (hu : Amplitude u) :
    orbitPairCost j z u ≤
      normAmp (weightAmp (orbitCalibrationTaper j 0) z) *
        normAmp (weightAmp (orbitCalibrationTaper j 0) u) := by
  unfold orbitPairCost
  apply (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans
  rw [orbit_calibration_pair_mass hz, orbit_calibration_pair_mass hu,
    Real.sqrt_sq (show 0 ≤ normAmp (weightAmp (orbitCalibrationTaper j 0) z) from Real.sqrt_nonneg _),
    Real.sqrt_sq (show 0 ≤ normAmp (weightAmp (orbitCalibrationTaper j 0) u) from Real.sqrt_nonneg _)]

private theorem pair_cost_weighted_sq (m : Space3 → ℝ) (z : Amp) (p : Space3) :
    ScalarModel.sq (weightAmp m z) p = |m p| ^ 2 * ScalarModel.sq z p := by
  unfold ScalarModel.sq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]

private theorem pair_cost_sq_nonneg (z : Amp) (p : Space3) : 0 ≤ ScalarModel.sq z p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pair_cost_annulus_transfer {j : ℕ} (t : Index j) (m w : Space3 → ℝ)
    {K : ℝ} (hK : 0 ≤ K) {z u : Amp} (hz : Amplitude z) (hu : Amplitude u)
    (hM : Amplitude (weightAmp m z)) (hW : Amplitude (weightAmp w u))
    (hPoint : ∀ p ∈ annulus t, ∀ q ∈ annulus t,
      |m p| * pairTaper t p * pairTaper t q ≤ K * |w q|) :
    normAmp (weightAmp (pairTaper t) (weightAmp m z)) * normAmp (weightAmp (pairTaper t) u) ≤
      K * normAmp ((annulus t).indicator z) * normAmp ((annulus t).indicator (weightAmp w u)) := by
  let A := weightAmp (pairTaper t) (weightAmp m z)
  let B := weightAmp (pairTaper t) u
  let Z := (annulus t).indicator z
  let U := (annulus t).indicator (weightAmp w u)
  have hA : Amplitude A := outer_taper_valid t hM
  have hB : Amplitude B := outer_taper_valid t hu
  have hZ : Amplitude Z := amplitude_indicator hz (annulus_measurable t)
  have hU : Amplitude U := amplitude_indicator hW (annulus_measurable t)
  have hSq (p q : Space3) :
      ScalarModel.sq A p * ScalarModel.sq B q ≤ K ^ 2 * ScalarModel.sq Z p * ScalarModel.sq U q := by
    by_cases hp : p ∈ annulus t
    · by_cases hq : q ∈ annulus t
      · have hLeft : 0 ≤ |m p| * pairTaper t p * pairTaper t q :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (pairTaper_bounds t p).1) (pairTaper_bounds t q).1
        have hWeight := pow_le_pow_left₀ hLeft (hPoint p hp q hq) 2
        have hZp : Z p = z p := indicator_of_mem hp _
        have hUq : U q = weightAmp w u q := indicator_of_mem hq _
        have hSqZ : ScalarModel.sq Z p = ScalarModel.sq z p := by simp only [ScalarModel.sq, hZp]
        have hSqU : ScalarModel.sq U q = ScalarModel.sq (weightAmp w u) q := by simp only [ScalarModel.sq, hUq]
        simp only [A, B, pair_cost_weighted_sq, hSqZ, hSqU,
          abs_of_nonneg (pairTaper_bounds t p).1, abs_of_nonneg (pairTaper_bounds t q).1]
        calc
          _ = (|m p| * pairTaper t p * pairTaper t q)^2 * (ScalarModel.sq z p * ScalarModel.sq u q) := by ring
          _ ≤ (K * |w q|)^2 * (ScalarModel.sq z p * ScalarModel.sq u q) := mul_le_mul_of_nonneg_right hWeight
            (mul_nonneg (pair_cost_sq_nonneg z p) (pair_cost_sq_nonneg u q))
          _ = _ := by ring
      · have hBq : ScalarModel.sq B q = 0 := by
          simp [B, pair_cost_weighted_sq, pairTaper, hq]
        rw [hBq, mul_zero]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair_cost_sq_nonneg Z p)) (pair_cost_sq_nonneg U q)
    · have hAp : ScalarModel.sq A p = 0 := by
        simp [A, pair_cost_weighted_sq, pairTaper, hp]
      rw [hAp, zero_mul]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair_cost_sq_nonneg Z p)) (pair_cost_sq_nonneg U q)
  have hQ (p : Space3) :
      ScalarModel.sq A p * normAmp B ^ 2 ≤ K ^ 2 * ScalarModel.sq Z p * normAmp U ^ 2 := by
    rw [← energy_annuli_density_norm B hB, ← energy_annuli_density_norm U hU,
      ← integral_const_mul, ← integral_const_mul]
    exact integral_mono_ae ((integrable_fibreNormSq hB).const_mul _)
      ((integrable_fibreNormSq hU).const_mul _) (ae_of_all _ (hSq p))
  have hP : normAmp A ^ 2 * normAmp B ^ 2 ≤ K ^ 2 * normAmp Z ^ 2 * normAmp U ^ 2 := by
    calc
      _ = ∫ p, ScalarModel.sq A p * normAmp B ^ 2 := by
        rw [integral_mul_const, energy_annuli_density_norm A hA]
      _ ≤ ∫ p, K ^ 2 * ScalarModel.sq Z p * normAmp U ^ 2 :=
        integral_mono_ae ((integrable_fibreNormSq hA).mul_const _)
          (((integrable_fibreNormSq hZ).const_mul _).mul_const _) (ae_of_all _ hQ)
      _ = _ := by
        rw [integral_mul_const, integral_const_mul, energy_annuli_density_norm Z hZ]
  change normAmp A * normAmp B ≤ K * normAmp Z * normAmp U
  have hNorm (v : Amp) : 0 ≤ normAmp v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (mul_nonneg (hNorm A) (hNorm B))
    (mul_nonneg (mul_nonneg hK (hNorm Z)) (hNorm U))).mp
  rw [mul_pow, mul_pow, mul_pow]
  exact hP

theorem orbit_pair_cost_transfer (j : ℕ) (m w : Space3 → ℝ) {K : ℝ} (hK : 0 ≤ K)
    {z u : Amp} (hz : Amplitude z) (hu : Amplitude u)
    (hM : Amplitude (weightAmp m z)) (hW : Amplitude (weightAmp w u))
    (hPoint : ∀ (t : Index j) (p : Space3), p ∈ annulus t → ∀ q ∈ annulus t,
      |m p| * pairTaper t p * pairTaper t q ≤ K * |w q|) :
    orbitPairCost j (weightAmp m z) u ≤ K * normAmp z * normAmp (weightAmp w u) := by
  let a (t : Index j) := normAmp ((annulus t).indicator z)
  let b (t : Index j) := normAmp ((annulus t).indicator (weightAmp w u))
  have hZ : Real.sqrt (∑ t : Index j, a t ^ 2) ≤ normAmp z :=
    (Real.sqrt_le_sqrt (orbit_calibration_annulus_mass_le hz)).trans_eq
      (Real.sqrt_sq (Real.sqrt_nonneg _))
  have hU : Real.sqrt (∑ t : Index j, b t ^ 2) ≤ normAmp (weightAmp w u) :=
    (Real.sqrt_le_sqrt (orbit_calibration_annulus_mass_le hW)).trans_eq
      (Real.sqrt_sq (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ t : Index j, K * a t * b t := Finset.sum_le_sum fun t _ =>
      pair_cost_annulus_transfer t m w hK hz hu hM hW (hPoint t)
    _ = K * ∑ t : Index j, a t * b t := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ K * (Real.sqrt (∑ t : Index j, a t ^ 2) * Real.sqrt (∑ t : Index j, b t ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b) hK
    _ ≤ _ := by
      rw [mul_assoc K]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hZ hU (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hK

end QG.Scalar.Dynamics.Einstein
