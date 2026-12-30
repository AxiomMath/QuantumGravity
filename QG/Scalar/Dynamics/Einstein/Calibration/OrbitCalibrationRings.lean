import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAssignmentSupport
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairMass

/-! Uniform masses for the anchor rings and the third ring of an assignment. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 4096

def orbitAnchorMass (j : ℕ) (z : Amp) : ℝ :=
  ∑ t : Index j, if responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings then
    normAmp ((annulus t).indicator z) else 0

def orbitThirdMass (j : ℕ) (z : Amp) : ℝ :=
  ∑ t : Index j, if responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j then
    Real.sqrt (radius t) * normAmp ((annulus t).indicator z) else 0

theorem orbit_anchor_mass_nonneg (j : ℕ) (z : Amp) : 0 ≤ orbitAnchorMass j z := by
  unfold orbitAnchorMass
  apply Finset.sum_nonneg
  intro t _
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem orbit_third_mass_nonneg (j : ℕ) (z : Amp) : 0 ≤ orbitThirdMass j z := by
  unfold orbitThirdMass
  apply Finset.sum_nonneg
  intro t _
  split
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact le_rfl

private theorem orbit_calibration_ring_injective {j : ℕ} :
    Function.Injective (responseCalibrationRingIndex (j := j)) := by
  intro a b h
  apply Fin.ext
  dsimp only [responseCalibrationRingIndex] at h
  omega

private theorem orbit_calibration_radius_le_one {j : ℕ} (t : Index j)
    (ht : responseCalibrationRingIndex t ≤ 0) : radius t ≤ 1 := by
  rw [show radius t = (2 : ℝ)^responseCalibrationRingIndex t from (Fields.responseCalibration_assignedRing t).2,
    ← zpow_zero (2 : ℝ)]
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr ht

private theorem orbit_calibration_annulus_le_taper {j : ℕ} {z : Amp} (hz : Amplitude z)
    (t : Index j) (ht : radius t ≤ 1) :
    normAmp ((annulus t).indicator z) ≤ 2 * normAmp (weightAmp (pairTaper t) z) := by
  let u := weightAmp (pairTaper t) z
  have hu : Amplitude u := by
    refine weighted_amp_of_bound hz (pairTaper_measurable t) zero_le_one ?_
    intro k
    change |pairTaper t k| ≤ 1
    rw [abs_of_nonneg (pairTaper_bounds t k).1]
    exact (pairTaper_bounds t k).2
  calc
    _ ≤ normAmp ((2 : ℝ) • u) := by
      refine normAmp_le_of_component_le (amplitude_indicator hz (annulus_measurable t))
        (Fields.line_valid hu 2) fun k s => ?_
      by_cases hk : k ∈ annulus t
      · have hk' : ‖k‖ ∈ Ico (radius t) (2 * radius t) := hk
        have hp : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr ((radius_pos t).trans_le hk'.1)
        have hSqrt : Real.sqrt ‖k‖ ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hk'.2, ht]⟩
        have hInv : (1/2 : ℝ) ≤ (Real.sqrt ‖k‖)⁻¹ := by
          simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hp).mpr hSqrt
        have hTaper : (1/2 : ℝ) ≤ pairTaper t k := by
          rw [pairTaper, Set.indicator_of_mem hk]
          exact le_min (by norm_num) hInv
        rw [Set.indicator_of_mem hk]
        change ‖z k s‖ ≤ ‖(2 : ℂ) * ((pairTaper t k : ℂ) * z k s)‖
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (pairTaper_bounds t k).1, ← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hTaper])
      · simp only [Set.indicator_of_notMem hk, Pi.zero_apply, norm_zero]
        exact norm_nonneg _
    _ = _ := by rw [normAmp_real_smul _ hu, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem orbit_calibration_weighted_rings {j : ℕ} {z : Amp} (hz : Amplitude z)
    (S : Finset (Index j)) (w : Index j → ℝ) (hw : ∀ t ∈ S, 0 ≤ w t)
    (hRadius : ∀ t ∈ S, radius t ≤ 1) (hWeight : (∑ t ∈ S, (w t)^2) ≤ 5) :
    (∑ t ∈ S, w t * normAmp ((annulus t).indicator z)) ≤
      6 * normAmp (weightAmp (orbitCalibrationTaper j 0) z) := by
  let a (t : Index j) := normAmp (weightAmp (pairTaper t) z)
  let N := normAmp (weightAmp (orbitCalibrationTaper j 0) z)
  have hPairSum : (∑ t ∈ S, (a t)^2) ≤ N^2 := by
    change (∑ t ∈ S, normAmp (weightAmp (pairTaper t) z)^2) ≤
      normAmp (weightAmp (orbitCalibrationTaper j 0) z)^2
    rw [← orbit_calibration_pair_mass hz]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun t _ _ => sq_nonneg _)
  have hN : Real.sqrt (∑ t ∈ S, (a t)^2) ≤ N :=
    (Real.sqrt_le_sqrt hPairSum).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
  have hW : Real.sqrt (∑ t ∈ S, (w t)^2) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hWeight.trans (by norm_num)⟩
  calc
    _ ≤ ∑ t ∈ S, w t * (2 * a t) := Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (orbit_calibration_annulus_le_taper hz t (hRadius t ht)) (hw t ht)
    _ = 2 * ∑ t ∈ S, w t * a t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 2 * (Real.sqrt (∑ t ∈ S, (w t)^2) * Real.sqrt (∑ t ∈ S, (a t)^2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S w a) (by norm_num)
    _ ≤ 2 * (3 * N) := mul_le_mul_of_nonneg_left
      (mul_le_mul hW hN (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
    _ = _ := by dsimp only [N]; ring

/-- Both restricted masses are bounded uniformly by the tapered unit-band norm. -/
theorem orbit_calibration_ring_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (z : Amp), Amplitude z →
      orbitAnchorMass j z ≤ C * normAmp (weightAmp (orbitCalibrationTaper j 0) z) ∧
      orbitThirdMass j z ≤ C * normAmp (weightAmp (orbitCalibrationTaper j 0) z) := by
  refine ⟨6, by norm_num, ?_⟩
  intro j z hz
  let A := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings)
  let U := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j)
  have hAnchor (t : Index j) (ht : t ∈ A) : responseCalibrationRingIndex t ≤ 0 := by
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).2).2
    omega
  have hThird (t : Index j) (ht : t ∈ U) : responseCalibrationRingIndex t ≤ 0 := by
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2
    omega
  constructor
  · have hCard : A.card ≤ 5 := by
      rw [← Finset.card_image_of_injOn orbit_calibration_ring_injective.injOn]
      have hSub : A.image responseCalibrationRingIndex ⊆ responseCalibrationAnchorRings := by
        intro e he
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp ht).2
      exact (Finset.card_le_card hSub).trans (by norm_num [responseCalibrationAnchorRings, Int.card_Ico])
    have hW : (∑ _t ∈ A, (1 : ℝ)^2) ≤ 5 := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hCard
    rw [orbitAnchorMass, ← Finset.sum_filter]
    have hBound := orbit_calibration_weighted_rings hz A (fun _ => 1)
      (fun _ _ => zero_le_one) (fun t ht => orbit_calibration_radius_le_one t (hAnchor t ht)) hW
    simpa only [one_mul] using hBound
  · let k (t : Index j) := (-responseCalibrationRingIndex t).toNat
    have hk (t : Index j) (ht : t ∈ U) : (k t : ℤ) = -responseCalibrationRingIndex t :=
      Int.toNat_of_nonneg (neg_nonneg.mpr (hThird t ht))
    have hInj : Set.InjOn k ↑U := by
      intro a ha b hb he
      apply orbit_calibration_ring_injective
      have hEq := congrArg (fun n : ℕ => (n : ℤ)) he
      rw [hk a ha, hk b hb] at hEq
      exact neg_injective hEq
    have hR (t : Index j) (ht : t ∈ U) : radius t = (1/2 : ℝ)^k t := by
      calc
        _ = (2 : ℝ)^responseCalibrationRingIndex t := (Fields.responseCalibration_assignedRing t).2
        _ = (2 : ℝ)^(-(k t : ℤ)) := by rw [hk t ht, neg_neg]
        _ = _ := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    have hW : (∑ t ∈ U, (Real.sqrt (radius t))^2) ≤ 5 := calc
      _ = ∑ t ∈ U, (1/2 : ℝ)^k t := Finset.sum_congr rfl fun t ht => by
        rw [Real.sq_sqrt (radius_pos t).le, hR t ht]
      _ = ∑ n ∈ U.image k, (1/2 : ℝ)^n := (Finset.sum_image hInj).symm
      _ ≤ ∑' n : ℕ, (1/2 : ℝ)^n := (summable_geometric_of_norm_lt_one
        (by norm_num : ‖(1/2 : ℝ)‖ < 1)).sum_le_tsum _ fun _ _ => by positivity
      _ ≤ 5 := by rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)]; norm_num
    rw [orbitThirdMass, ← Finset.sum_filter]
    exact orbit_calibration_weighted_rings hz U (fun t => Real.sqrt (radius t))
      (fun _ _ => Real.sqrt_nonneg _) (fun t ht => orbit_calibration_radius_le_one t (hThird t ht)) hW

end QG.Scalar.Dynamics.Einstein
