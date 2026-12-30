import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsidePlancherel
import QG.Scalar.Fields.Transfers.MovingDistinguishedSector
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-! The outside Cartesian row and its exact additive occupation price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private countContact_join_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
open private countOneMode countOneMode_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private distinguishedDensity_integrable from QG.Scalar.Fields.Transfers.MovingDistinguishedSector

private def outsideCartesianReorder (n : ℕ) : ((Modes n × Space3) × Spins 1) ≃ᵐ Modes 1 × Modes n :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl (Modes n)).prodCongr countOneMode).trans
      MeasurableEquiv.prodComm)

private theorem outsideCartesianReorder_preserving (n : ℕ) :
    MeasurePreserving (outsideCartesianReorder n) (((dm n).prod volume).prod Measure.count)
      ((dm 1).prod (dm n)) :=
  Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id (dm n)).prod countOneMode_preserving).comp
      (measurePreserving_prodAssoc (dm n) volume (Measure.count : Measure (Spins 1))))

/-- The outside component in the original spectator coordinates, before
identifying it with the corresponding screened Fock annihilator. -/
def responseCalibrationOutsideCartesian {n : ℕ} (hbar s r : ℝ) (B : Set Space3)
    (u : Sector (1+n)) (i : Spins 1) (p : Modes n × Space3) : ℂ :=
  responseCalibrationOutsideFourier
    (fun k => (responseCalibrationOutsideWeight hbar s r B k : ℂ) *
      raw u ((fun _ => k), i) p.1) p.2

/-- The complete Cartesian position row is square integrable, and its
integrated squared norm is exactly the additive squared multiplier
expectation in the original occupation. -/
theorem responseCalibration_outsideCartesian_norm {n : ℕ} {hbar s r : ℝ}
    (hh : 0 ≤ hbar) (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
    {u : Sector (1+n)} (hu : SymmetricSector u) :
    (∀ i : Spins 1, MemLp (responseCalibrationOutsideCartesian hbar s r B u i) 2
      ((dm n).prod volume)) ∧
    (∑ i : Spins 1, ∫ p, ‖responseCalibrationOutsideCartesian hbar s r B u i p‖^2
      ∂(dm n).prod volume) =
      ∫ p : Modes (1+n), (∑ j, responseCalibrationOutsideWeight hbar s r B (p.1 j)^2) *
        ‖u p.1 p.2‖^2 ∂dm (1+n) := by
  let f (k : Space3) := (responseCalibrationOutsideWeight hbar s r B k : ℂ)
  let W (k : Space3) := responseCalibrationOutsideWeight hbar s r B k ^ 2
  let U (p : (Modes n × Space3) × Spins 1) := raw u ((fun _ => p.1.2), p.2) p.1.1
  let C := 2 * hbar * (min 1 s⁻¹ * s) / r^2
  have hC : 0 ≤ C := by positivity
  have hF : MemLp f 2 volume := responseCalibration_outsideWeight_memLp hh hs hr hB
  have hW (k : Space3) : W k ∈ Icc 0 C := by
    refine ⟨sq_nonneg _, (responseCalibration_outsideWeight_sq_le hh hs B k).trans ?_⟩
    exact mul_le_of_le_one_right hC (by split <;> norm_num)
  have hSup : ∀ᵐ k ∂volume, ‖f k‖ ≤ Real.sqrt C := ae_of_all _ fun k => by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hC]
    simpa only [f, W, Complex.norm_real, Real.norm_eq_abs, sq_abs] using (hW k).2
  have huU : MemLp U 2 (((dm n).prod volume).prod Measure.count) := by
    have h := (sector_memLp hu).comp_measurePreserving (countContact_join_preserving n)
    exact h.const_mul _
  have huI := huU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have huRow (i : Spins 1) : MemLp (fun p => U (p,i)) 2 ((dm n).prod volume) :=
    (memLp_two_iff_integrable_sq_norm
      (Measure.ae_count_iff.mp huU.aestronglyMeasurable.prodMk_right i)).mpr
      (Measure.ae_count_iff.mp huI.prod_left_ae i)
  have h (i : Spins 1) := responseCalibration_outsideFourier_plancherel hF (huRow i) hSup
  have hfreal (k : Space3) : conj (f k) = f k := Complex.conj_ofReal _
  simp only [hfreal] at h
  refine ⟨fun i => (h i).1, ?_⟩
  let G := movingDistinguishedWave W u
  let Z (p : (Modes n × Space3) × Spins 1) := f p.1.2 * U p
  have hZ (p : (Modes n × Space3) × Spins 1) : Z p = G (outsideCartesianReorder n p) := by
    change f p.1.2 * U p =
      (Real.sqrt (responseCalibrationOutsideWeight hbar s r B p.1.2 ^ 2) : ℂ) * U p
    rw [Real.sqrt_sq (responseCalibration_outsideWeight_nonneg hr B p.1.2)]
  have hG : MemLp G 2 ((dm 1).prod (dm n)) ∧ _ :=
    movingDistinguished_sector_norm ((responseCalibration_outsideWeight_measurable hbar s r hB).pow_const 2) hW hu
  have hInt : Integrable (fun p => ‖Z p‖^2) (((dm n).prod volume).prod Measure.count) := by
    simp_rw [hZ]
    exact (outsideCartesianReorder_preserving n).integrable_comp_of_integrable
      (hG.1.integrable_norm_pow (by decide))
  calc
    _ = ∑ i : Spins 1, ∫ p, ‖Z (p,i)‖^2 ∂(dm n).prod volume :=
      Finset.sum_congr rfl fun i _ => (h i).2
    _ = ∫ p, ‖Z p‖^2 ∂((dm n).prod volume).prod Measure.count := by
      rw [integral_prod_symm _ hInt, integral_count]
    _ = ∫ p, ‖G p‖^2 ∂(dm 1).prod (dm n) := by
      simp_rw [hZ]
      exact (outsideCartesianReorder_preserving n).integral_comp' (fun p => ‖G p‖^2)
    _ = _ := hG.2

/-- The integrated outside row sees only the original annular number,
even when the input total occupation is much larger. -/
theorem responseCalibration_outsideCartesian_sector_le {H : Hilbert} (S : Sectors H) (n K : ℕ)
    {hbar s r : ℝ} (hh : 0 ≤ hbar) (hs : 0 < s) (hr : 0 ≤ r)
    {B : Set Space3} (hB : MeasurableSet B) (v : H.E)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} v = v) :
    (∑ i : Spins 1, ∫ p, ‖responseCalibrationOutsideCartesian hbar s r B (S.wave (1+n) v) i p‖^2
      ∂(dm n).prod volume) ≤ (2 * hbar * (min 1 s⁻¹ * s) / r^2) * K *
        (sectorInner (S.wave (1+n) v) (S.wave (1+n) v)).re := by
  let A := responseCalibrationOutsideAnnulus s
  let N := relativeEntry_countBandNumber A (responseCalibration_outsideAnnulus_measurable s)
  let C := 2 * hbar * (min 1 s⁻¹ * s) / r^2
  let W (p : Space3) := responseCalibrationOutsideWeight hbar s r B p ^ 2
  let u := S.wave (1+n) v
  have hC : 0 ≤ C := by positivity
  have hP := N.spectral_event S {(K : ℝ)} (measurableSet_singleton _) (1+n) v
  rw [hv] at hP
  have hUp (p : Modes (1+n)) : (∑ i, W (p.1 i)) ≤ C * N.value (1+n) p.1 := by
    change (∑ i, W (p.1 i)) ≤ C * ∑ i, (if p.1 i ∈ A then 1 else 0)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => responseCalibration_outsideWeight_sq_le hh hs B (p.1 i)
  have hSumInt : Integrable (fun p : Modes (1+n) => (∑ i, W (p.1 i)) * ‖u p.1 p.2‖^2)
      (dm (1+n)) := by
    have hW (p : Space3) : W p ∈ Icc 0 C := by
      refine ⟨sq_nonneg _, (responseCalibration_outsideWeight_sq_le hh hs B p).trans ?_⟩
      exact mul_le_of_le_one_right hC (by split <;> norm_num)
    rw [show (fun p : Modes (1+n) => (∑ i, W (p.1 i)) * ‖u p.1 p.2‖^2) =
        fun p => ∑ i, W (p.1 i) * ‖u p.1 p.2‖^2 from by funext p; rw [Finset.sum_mul]]
    exact integrable_finsetSum _ fun i _ => (distinguishedDensity_integrable
      ((responseCalibration_outsideWeight_measurable hbar s r hB).pow_const 2) hW (S.valid _ v) i)
  calc
    _ = ∫ p : Modes (1+n), (∑ j, W (p.1 j)) * ‖u p.1 p.2‖^2 ∂dm (1+n) :=
      (responseCalibration_outsideCartesian_norm hh hs hr hB (S.valid _ v)).2
    _ ≤ ∫ p : Modes (1+n), (C * K) * ‖u p.1 p.2‖^2 ∂dm (1+n) := by
      apply integral_mono_ae hSumInt (((sector_memLp (S.valid _ v)).integrable_norm_pow (by decide)).const_mul _)
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (1+n))))
        (ν := (Measure.count : Measure (Spins (1+n))))).ae hP] with p hp
      by_cases hpK : N.value (1+n) p.1 ∈ ({(K : ℝ)} : Set ℝ)
      · have he : N.value (1+n) p.1 = K := hpK
        exact mul_le_mul_of_nonneg_right ((hUp p).trans_eq (congrArg (C * ·) he)) (sq_nonneg _)
      · have hz : u p.1 p.2 = 0 := by
          rw [ite_eq_right hpK] at hp
          exact congrFun hp p.2
        change (∑ i, W (p.1 i)) * ‖u p.1 p.2‖ ^ 2 ≤ (C * K) * ‖u p.1 p.2‖ ^ 2
        rw [hz, norm_zero, zero_pow (by decide), mul_zero, mul_zero]
    _ = (C * K) * (sectorInner u u).re := by rw [integral_const_mul, sector_integral_sq (S.valid _ v)]

end QG.Scalar.Fields
