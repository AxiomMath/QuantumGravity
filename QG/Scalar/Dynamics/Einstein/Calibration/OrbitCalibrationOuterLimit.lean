import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairMass
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAssignmentSupport

/-! Exact mass and a common integrable majorant for the exterior position densities. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ENNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private outer_taper_valid outer_fourier_data from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The exterior pairing summed over the incident annuli. -/
def orbitOuterSum (j : ℕ) (z u : Amp) (p : Space3) : ℝ :=
  ∑ t : Index j, orbitOuterPair t z u p

theorem orbit_outer_sum_integrable (j : ℕ) {z u : Amp} (hz : Amplitude z) (hu : Amplitude u) :
    Integrable (orbitOuterSum j z u) :=
  (orbit_outer_pair_sum_bound (j := j) hz hu).1

private theorem orbit_outer_pair_self {j : ℕ} (t : Index j) (z : Amp) (p : Space3) :
    orbitOuterPair t z z p = ∑ a : Component, ‖orbitOuterFourier t z a p‖ ^ 2 := by
  simp only [orbitOuterPair, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem orbit_outer_sum_symm (j : ℕ) (z u : Amp) (p : Space3) :
    orbitOuterSum j z u p = orbitOuterSum j u z p := by
  unfold orbitOuterSum orbitOuterPair
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
  have h : conj (conj (orbitOuterFourier t z a p) * orbitOuterFourier t u a p) =
      conj (orbitOuterFourier t u a p) * orbitOuterFourier t z a p := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [← h, Complex.conj_re]

theorem orbit_outer_sum_nonneg (j : ℕ) (z : Amp) (p : Space3) : 0 ≤ orbitOuterSum j z z p := by
  simp only [orbitOuterSum, orbit_outer_pair_self]
  exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun a _ => sq_nonneg _

private theorem orbit_outer_pair_mass {j : ℕ} (t : Index j) {z : Amp} (hz : Amplitude z) :
    (∫ p, orbitOuterPair t z z p) = normAmp (weightAmp (pairTaper t) z) ^ 2 := by
  have ht := outer_taper_valid t hz
  calc
    _ = ∑ a : Component, ∫ p, ‖orbitOuterFourier t z a p‖ ^ 2 := by
      simp_rw [orbit_outer_pair_self]
      exact integral_finsetSum _ fun a _ => (outer_fourier_data t ht a).1.integrable_norm_pow (by decide)
    _ = ∑ a : Component, ∫ p, ‖weightAmp (pairTaper t) z p a‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => (outer_fourier_data t ht a).2
    _ = ∫ p, ScalarModel.sq (weightAmp (pairTaper t) z) p := by
      unfold ScalarModel.sq
      exact (integral_finsetSum _ fun a _ => (ht.1 a).integrable_norm_pow (by decide)).symm
    _ = _ := energy_annuli_density_norm _ ht

theorem orbit_outer_sum_mass (j : ℕ) {z : Amp} (hz : Amplitude z) :
    (∫ p, orbitOuterSum j z z p) = normAmp (weightAmp (orbitCalibrationTaper j 0) z) ^ 2 := by
  calc
    _ = ∑ t : Index j, ∫ p, orbitOuterPair t z z p :=
      integral_finsetSum _ fun t _ => (orbit_outer_pair_bound t hz hz).1
    _ = ∑ t : Index j, normAmp (weightAmp (pairTaper t) z) ^ 2 :=
      Finset.sum_congr rfl fun t _ => orbit_outer_pair_mass t hz
    _ = _ := orbit_calibration_pair_mass hz

theorem orbit_outer_sum_mass_le (j : ℕ) {z : Amp} (hz : Amplitude z) :
    (∫ p, orbitOuterSum j z z p) ≤ normAmp z ^ 2 := by
  rw [orbit_outer_sum_mass j hz, ← orbit_calibration_pair_mass hz]
  exact orbit_calibration_pair_mass_le hz

private theorem orbit_outer_clog_mono {i j : ℕ} (hij : i ≤ j) :
    Nat.clog 2 (i^128) ≤ Nat.clog 2 (j^128) :=
  Nat.clog_mono_right 2 (pow_le_pow_left' hij _)

private def orbitOuterRingEmbedding {i j : ℕ} (hij : i ≤ j) : Index i ↪ Index j where
  toFun t := ⟨t.val + (Nat.clog 2 (j^128) - Nat.clog 2 (i^128)), by
    have hMono := orbit_outer_clog_mono hij
    have ht : t.val < 2 * Nat.clog 2 (i^128) := t.isLt
    omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    have h := congrArg Fin.val hab
    exact Nat.add_right_cancel h

private theorem orbit_outer_ring_embedding_radius {i j : ℕ} (hij : i ≤ j) (t : Index i) :
    radius (orbitOuterRingEmbedding hij t) = radius t := by
  have hMono := orbit_outer_clog_mono hij
  have hRing : responseCalibrationRingIndex (orbitOuterRingEmbedding hij t) =
      responseCalibrationRingIndex t := by
    simp only [responseCalibrationRingIndex, responseCalibrationWidth_eq_clog]
    change ((t.val + (Nat.clog 2 (j^128) - Nat.clog 2 (i^128)) : ℕ) : ℤ) -
      (Nat.clog 2 (j^128) : ℤ) = (t.val : ℤ) - (Nat.clog 2 (i^128) : ℤ)
    omega
  rw [show radius (orbitOuterRingEmbedding hij t) =
      (2 : ℝ)^responseCalibrationRingIndex (orbitOuterRingEmbedding hij t) from
      (responseCalibration_assignedRing (orbitOuterRingEmbedding hij t)).2,
    show radius t = (2 : ℝ)^responseCalibrationRingIndex t from (responseCalibration_assignedRing t).2, hRing]

private theorem orbit_outer_ring_embedding_pair {i j : ℕ} (hij : i ≤ j) (t : Index i)
    (z u : Amp) (p : Space3) :
    orbitOuterPair (orbitOuterRingEmbedding hij t) z u p = orbitOuterPair t z u p := by
  have hAnn : annulus (orbitOuterRingEmbedding hij t) = annulus t := by
    simp only [annulus, orbit_outer_ring_embedding_radius hij]
  simp only [orbitOuterPair, orbitOuterFourier, pairTaper, hAnn]

theorem orbit_outer_sum_mono (z : Amp) (p : Space3) : Monotone (fun j => orbitOuterSum j z z p) := by
  intro i j hij
  let E := orbitOuterRingEmbedding hij
  calc
    orbitOuterSum i z z p = ∑ t ∈ (Finset.univ : Finset (Index i)).image E, orbitOuterPair t z z p := by
      rw [Finset.sum_image E.injective.injOn]
      exact Finset.sum_congr rfl fun t _ => (orbit_outer_ring_embedding_pair hij t z z p).symm
    _ ≤ orbitOuterSum j z z p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => by
        rw [orbit_outer_pair_self]
        exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- The exterior diagonal densities of all stages have a common integrable majorant. -/
theorem orbit_outer_sum_majorant {z : Amp} (hz : Amplitude z) :
    ∃ M : Space3 → ℝ, Integrable M ∧ ∀ᵐ p ∂volume, ∀ j : ℕ, orbitOuterSum j z z p ≤ M p := by
  let F (j : ℕ) (p : Space3) := ENNReal.ofReal (orbitOuterSum j z z p)
  let S (p : Space3) := ⨆ j, F j p
  have hF (j : ℕ) : AEMeasurable (F j) volume :=
    (orbit_outer_sum_integrable j hz hz).aemeasurable.ennreal_ofReal
  have hFM : ∀ᵐ p ∂volume, Monotone (fun j => F j p) :=
    ae_of_all _ fun p i j hij => ENNReal.ofReal_le_ofReal (orbit_outer_sum_mono z p hij)
  have hSM : AEMeasurable S volume := AEMeasurable.iSup hF
  have hFin : (∫⁻ p, S p ∂volume) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := normAmp z ^ 2))
    change (∫⁻ p, ⨆ j, F j p ∂volume) ≤ _
    rw [lintegral_iSup' hF hFM]
    apply iSup_le
    intro j
    change (∫⁻ p, ENNReal.ofReal (orbitOuterSum j z z p) ∂volume) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (orbit_outer_sum_integrable j hz hz)
      (ae_of_all _ (orbit_outer_sum_nonneg j z))]
    exact ENNReal.ofReal_le_ofReal (orbit_outer_sum_mass_le j hz)
  refine ⟨fun p => (S p).toReal, integrable_toReal_of_lintegral_ne_top hSM hFin, ?_⟩
  filter_upwards [ae_lt_top' hSM hFin] with p hp j
  rw [← ENNReal.toReal_ofReal (orbit_outer_sum_nonneg j z p)]
  exact ENNReal.toReal_mono hp.ne (le_iSup (fun j => F j p) j)

end QG.Scalar.Dynamics.Einstein
