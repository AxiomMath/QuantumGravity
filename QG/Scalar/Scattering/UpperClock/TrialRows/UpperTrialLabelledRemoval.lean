import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularWeightedDensity
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreL2

/-! The raw divided three-leg budget on the original labelled Fock
column, including the complete active/inactive count normalization. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson
open private trialAnnularChangedLegMap from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialSectorDensity_ae_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

private theorem trialSectorDensity_scale {n : ℕ} (N : ℕ) (v : Sector n) (k : Shell n) :
    trialSectorDensity (fun z i => (Real.sqrt (N : ℝ) : ℂ) * v z i) k =
      (N : ℝ≥0∞) * trialSectorDensity v k := by
  simp only [trialSectorDensity, enorm_mul, mul_pow, Finset.mul_sum]
  have h : ‖(Real.sqrt (N : ℝ) : ℂ)‖ₑ ^ (2 : ℕ) = (N : ℝ≥0∞) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  simp only [h]

private theorem trialSectorDensity_withDensity {n : ℕ} {v : Sector n} {B : Set (Shell n)}
    (hB : MeasurableSet B) :
    (∫⁻ k in B, trialSectorDensity v k) = sectorMass v B := by
  rw [sectorMass, withDensity_apply _ hB]
  apply lintegral_congr
  intro k
  simp only [trialSectorDensity, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem trialTripleWeight_split (c : Constants) {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    ENNReal.ofReal (∏ i, c.hbar * ‖k i‖) =
      ENNReal.ofReal (r^6) * ENNReal.ofReal (∏ i, c.hbar * ‖k i‖ / r^2) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 6)]
  congr 1
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp [hr.ne']

set_option maxHeartbeats 1200000 in
/-- Every two-sided capped Wick diagonal uses this bound on the
normalized labelled input. The energy cap is physical, and the
falling factorial contains exactly the active occupation. -/
theorem trialLabelledCappedRemoval {c : Constants} (x : Realized c)
    {a r : ℝ} (hr : 0 < r) {V : Set Space3} (hV : MeasurableSet V)
    (s d : ℕ) (u : x.H.E) :
    let p := s+3
    let v := x.F.energy.P (Iic (c.mass*(4*a*r^2))) u
    let f := trialAnnularChangedLegMap s d hV 3 (trialAnnularFockLabelledInput x.F hV p d v)
    let zE := ∫⁻ z, trialTripleEnergyDensity c z.2 (f z)
      ∂(trialChangedLegSpectators (trialAnnularSpectators V d) s).prod volume
    zE < ⊤ ∧ ENNReal.ofReal (trialDividedLadderFactor r 3 3 s) * zE ≤
      ENNReal.ofReal ((4*c.mass*a)^3) * ENNReal.ofReal (‖trialAnnularProjection x.F hV p d v‖ ^ 2) := by
  intro p v f zE
  let N := (p+d).choose p
  let A := trialActivePattern V (trialAnnularPattern p d)
  let ρ := trialSectorDensity (x.F.wave (p+d) v)
  let g (k : Shell 3) := ENNReal.ofReal (∏ i, c.hbar * ‖k i‖ / r^2)
  let b : Fin 3 ↪ Fin p := Fin.natAddEmb s
  let k₃ (z : Shell (p+d)) (i : Fin 3) := z ((b i).castAdd d)
  have hρ : AEMeasurable ρ (volume : Measure (Shell (p+d))) :=
    Finset.aemeasurable_fun_sum _ fun i _ => ((x.F.valid _ v).1 i).aestronglyMeasurable.enorm.pow_const 2
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp
    (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).norm.const_mul _).div_const _)
  have hF_app (k : Shell p × Shell d) : k₃ (Fin.append k.1 k.2) = fun i => k.1 (i.natAdd s) := by
    funext i
    exact Fin.append_left _ _ _
  have hzE : zE = ENNReal.ofReal (r^6) * (N : ℝ≥0∞) * ∫⁻ k in A, g (k₃ k) * ρ k := by
    let m := (trialChangedLegSpectators (trialAnnularSpectators V d) s).prod (volume : Measure (Shell 3))
    have hm : Measurable (fun z : (((Shell d × Spins d) × Shell s) × Spins s) × Shell 3 =>
        g z.2 * ∑ i : Spins 3, ‖f z i‖ₑ ^ (2 : ℕ)) :=
      (hgm.comp measurable_snd).mul (Finset.measurable_sum _ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable.comp
          (Lp.stronglyMeasurable f).measurable).enorm.pow_const 2)
    have hSplit : zE = ENNReal.ofReal (r^6) *
        ∫⁻ z, g z.2 * ∑ i : Spins 3, ‖f z i‖ₑ ^ (2 : ℕ) ∂m := by
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro z
      rw [trialTripleEnergyDensity, trialTripleWeight_split c hr, mul_assoc]
    rw [hSplit, trialAnnularChangedLegMap_weighted hV s d 3 g hgm]
    have hAnn := trialAnnularFockLabelledInput_weighted x.F hV p d v (fun k => g (k₃ k))
    simp_rw [hF_app] at hAnn
    rw [hAnn]
    rw [mul_assoc]
    congr 1
    have hPoint : ∀ k, g (k₃ k) * trialSectorDensity
        (fun z i => (Real.sqrt (N : ℝ) : ℂ) * x.F.wave (p+d) v z i) k =
        (N : ℝ≥0∞) * (g (k₃ k) * ρ k) := by
      intro k
      rw [trialSectorDensity_scale, mul_left_comm]
    change (∫⁻ k in A, g (k₃ k) * trialSectorDensity
      (fun z i => (Real.sqrt (N : ℝ) : ℂ) * x.F.wave (p+d) v z i) k) = _
    simp_rw [hPoint]
    have hM : AEMeasurable (fun k => g (k₃ k) * ρ k) (volume.restrict A) :=
      ((hgm.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply ((b i).castAdd d))).aemeasurable.mul hρ).restrict
    rw [lintegral_const_mul'' _ hM]
  have hNorm : (N : ℝ≥0∞) * (∫⁻ k in A, ρ k) =
      ENNReal.ofReal (‖trialAnnularProjection x.F hV p d v‖^2) := by
    rw [trialAnnularProjection_norm_sq]
    have hB : MeasurableSet (trialActiveCountEvent V (p+d) p) :=
      trialActiveCountEvent_measurable hV _ _
    let : IsFiniteMeasure (sectorMass (x.F.wave (p+d) v)) := sectorMass_finite (x.F.valid _ v)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← trialSectorDensity_withDensity hB]
    simpa only [card_trialAnnularPattern, A, N, trialActiveCountEvent] using
      (trialActiveCount_lintegral hV (trialAnnularPattern p d)
        (trialSectorDensity_ae_perm (x.F.valid _ v))).symm
  have hRem : (p.descFactorial 3 : ℝ≥0∞) * (∫⁻ k in A, g (k₃ k) * ρ k) ≤
      ENNReal.ofReal ((4*c.mass*a)^3) * ∫⁻ k in A, ρ k :=
    trialRawDividedPhysicalActiveRemoval x (a := a) hr hV (p := p) (q := d) u b
  have hPrice : ENNReal.ofReal (trialDividedLadderFactor r 3 3 s) * zE ≤
      ENNReal.ofReal ((4*c.mass*a)^3) * ENNReal.ofReal (‖trialAnnularProjection x.F hV p d v‖ ^ 2) := by
    have hh : ENNReal.ofReal (trialDividedLadderFactor r 3 3 s) * ENNReal.ofReal (r^6) =
        (p.descFactorial 3 : ℝ≥0∞) := by
      rw [trialDividedLadderFactor_three, ← ENNReal.ofReal_mul
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le 6)), div_mul_cancel₀ _ (pow_ne_zero 6 hr.ne'),
        ENNReal.ofReal_natCast]
    rw [hzE, ← mul_assoc, ← mul_assoc, hh, ← hNorm]
    calc
      _ = (N : ℝ≥0∞) * ((p.descFactorial 3 : ℝ≥0∞) * ∫⁻ k in A, g (k₃ k) * ρ k) := by ac_rfl
      _ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal ((4*c.mass*a)^3) * ∫⁻ k in A, ρ k) :=
        mul_le_mul' le_rfl hRem
      _ = _ := by ac_rfl
  refine ⟨?_, hPrice⟩
  have hpos : 0 < trialDividedLadderFactor r 3 3 s := by
    rw [trialDividedLadderFactor_three]
    exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))) (pow_pos hr _)
  by_contra! ht
  have ht' : zE = ⊤ := top_unique ht
  rw [ht', ENNReal.mul_top (by simpa only [ne_eq, ENNReal.ofReal_eq_zero,
    not_le] using hpos)] at hPrice
  exact ((ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).not_ge hPrice)

end QG.Scalar.Scattering
