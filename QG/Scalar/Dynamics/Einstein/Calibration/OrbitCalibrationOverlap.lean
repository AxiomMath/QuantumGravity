import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings

/-! Bounded overlap of the calibration anchor rings in the original energy coordinates. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private orbit_calibration_ring_injective from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings
open private orbit_calibration_indicator_norm from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairMass
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def physicalAnchorAnnulus (L : ℝ) (d : ℕ) (e : ℤ) : Set Space3 :=
  (fun k : Space3 => ‖k‖) ⁻¹'
    Ico (L * (2 : ℝ)^e / (2 : ℝ)^d) (2 * (L * (2 : ℝ)^e / (2 : ℝ)^d))

private theorem physical_anchor_annulus_measurable (L : ℝ) (d : ℕ) (e : ℤ) :
    MeasurableSet (physicalAnchorAnnulus L d e) :=
  measurableSet_Ico.preimage measurable_id.norm

private theorem physical_anchor_annulus_disjoint {L : ℝ} (hL : 0 < L) (e : ℤ) :
    Pairwise (fun d d' : ℕ => Disjoint (physicalAnchorAnnulus L d e) (physicalAnchorAnnulus L d' e)) := by
  have hOrdered {d d' : ℕ} (hdd' : d < d') :
      Disjoint (physicalAnchorAnnulus L d e) (physicalAnchorAnnulus L d' e) := by
    have hDen : (2 : ℝ)^d * 2 ≤ (2 : ℝ)^d' := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hdd')
    have hBound : 2 * (L * (2 : ℝ)^e / (2 : ℝ)^d') ≤ L * (2 : ℝ)^e / (2 : ℝ)^d := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (L * (2 : ℝ)^e) * ((2 : ℝ)^d * 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)
    apply Set.disjoint_left.mpr
    intro p hp hp'
    change _ ≤ ‖p‖ ∧ ‖p‖ < _ at hp hp'
    exact (not_lt_of_ge (hBound.trans hp.1)) hp'.2
  intro d d' hNe
  rcases lt_or_gt_of_ne hNe with h | h
  · exact hOrdered h
  · exact (hOrdered h).symm

private theorem orbit_anchor_annulus_transport {L : ℝ} (hL : 0 < L) (d : ℕ) {j : ℕ}
    (t : Index j) (z : Amp) :
    normAmp ((annulus t).indicator (dilate (L / (2 : ℝ)^d) z)) =
      normAmp ((physicalAnchorAnnulus L d (responseCalibrationRingIndex t)).indicator z) := by
  let ρ := L / (2 : ℝ)^d
  let S := physicalAnchorAnnulus L d (responseCalibrationRingIndex t)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hEndpoint : L * (2 : ℝ)^responseCalibrationRingIndex t / (2 : ℝ)^d = ρ * radius t := by
    rw [show radius t = (2 : ℝ)^responseCalibrationRingIndex t from (Fields.responseCalibration_assignedRing t).2]
    dsimp [ρ]
    ring
  have hMem (k : Space3) : k ∈ annulus t ↔ ρ • k ∈ S := by
    change ‖k‖ ∈ Ico (radius t) (2 * radius t) ↔
      ‖ρ • k‖ ∈ Ico _ (2 * (L * (2 : ℝ)^responseCalibrationRingIndex t / (2 : ℝ)^d))
    rw [norm_smul, Real.norm_of_nonneg hρ.le, hEndpoint, mul_left_comm (2 : ℝ) ρ]
    simp only [mem_Ico, mul_le_mul_iff_right₀ hρ, mul_lt_mul_iff_right₀ hρ]
  have hCut : (annulus t).indicator (dilate ρ z) = dilate ρ (S.indicator z) := by
    funext k a
    by_cases hk : k ∈ annulus t
    · simp only [Set.indicator_of_mem hk, dilate, Set.indicator_of_mem ((hMem k).mp hk)]
    · have hPhysical : ρ • k ∉ S := fun h => hk ((hMem k).mpr h)
      simp only [Set.indicator_of_notMem hk, dilate, Set.indicator_of_notMem hPhysical,
        Pi.zero_apply, mul_zero]
  change normAmp ((annulus t).indicator (dilate ρ z)) = normAmp (S.indicator z)
  rw [hCut]
  simp only [normAmp, dilate_pair hρ]

private theorem anchor_ring_card : responseCalibrationAnchorRings.card = 5 := by
  norm_num [responseCalibrationAnchorRings, Int.card_Ico]

private theorem orbit_anchor_mass_sq (L : ℝ) (hL : 0 < L) (d j : ℕ) (z : Amp) :
    orbitAnchorMass j (dilate (L / (2 : ℝ)^d) z) ^ 2 ≤
      5 * ∑ e ∈ responseCalibrationAnchorRings, normAmp ((physicalAnchorAnnulus L d e).indicator z) ^ 2 := by
  let A := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings)
  let M (e : ℤ) := normAmp ((physicalAnchorAnnulus L d e).indicator z)
  have hImage : A.image responseCalibrationRingIndex ⊆ responseCalibrationAnchorRings := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp ht).2
  have hMass : orbitAnchorMass j (dilate (L / (2 : ℝ)^d) z) =
      ∑ e ∈ A.image responseCalibrationRingIndex, M e := by
    rw [orbitAnchorMass, ← Finset.sum_filter, Finset.sum_image orbit_calibration_ring_injective.injOn]
    exact Finset.sum_congr rfl fun t _ => orbit_anchor_annulus_transport hL d t z
  have hLe : orbitAnchorMass j (dilate (L / (2 : ℝ)^d) z) ≤
      ∑ e ∈ responseCalibrationAnchorRings, M e := by
    rw [hMass]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImage fun _ _ _ => Real.sqrt_nonneg _
  refine (pow_le_pow_left₀ (orbit_anchor_mass_nonneg _ _) hLe 2).trans ?_
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq responseCalibrationAnchorRings (fun _ => (1 : ℝ)) M
  simpa only [one_mul, one_pow, Finset.sum_const, anchor_ring_card, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat] using hCauchy

private theorem orbit_anchor_fixed_ring_mass {L : ℝ} (hL : 0 < L) (D : Finset ℕ) (e : ℤ)
    {z : Amp} (hz : Amplitude z) :
    (∑ d ∈ D, normAmp ((physicalAnchorAnnulus L d e).indicator z) ^ 2) ≤ normAmp z ^ 2 := by
  simp_rw [orbit_calibration_indicator_norm hz (physical_anchor_annulus_measurable L _ e)]
  rw [← integral_biUnion_finset (f := ScalarModel.sq z) D (fun d _ => physical_anchor_annulus_measurable L d e)
    (fun _ _ _ _ hNe => physical_anchor_annulus_disjoint hL e hNe)
    (fun _ _ => (integrable_fibreNormSq hz).integrableOn), ← energy_annuli_density_norm z hz]
  exact setIntegral_le_integral (integrable_fibreNormSq hz)
    (ae_of_all _ fun k => Finset.sum_nonneg fun a _ => sq_nonneg ‖z k a‖)

/-- The squared anchor masses of any finite schedule are bounded by the original energy norm. -/
theorem orbit_anchor_mass_overlap (L : ℝ) (hL : 0 < L) (D : Finset ℕ) (j : ℕ → ℕ)
    {z : Amp} (hz : Amplitude z) :
    (∑ d ∈ D, orbitAnchorMass (j d) (dilate (L / (2 : ℝ)^d) z) ^ 2) ≤ 25 * normAmp z ^ 2 := by
  let a (d : ℕ) (e : ℤ) := normAmp ((physicalAnchorAnnulus L d e).indicator z) ^ 2
  calc
    _ ≤ ∑ d ∈ D, 5 * ∑ e ∈ responseCalibrationAnchorRings, a d e :=
      Finset.sum_le_sum fun d _ => orbit_anchor_mass_sq L hL d (j d) z
    _ = 5 * ∑ e ∈ responseCalibrationAnchorRings, ∑ d ∈ D, a d e := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 5 * ∑ _e ∈ responseCalibrationAnchorRings, normAmp z ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e _ => orbit_anchor_fixed_ring_mass hL D e hz) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, anchor_ring_card, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end QG.Scalar.Dynamics.Einstein
