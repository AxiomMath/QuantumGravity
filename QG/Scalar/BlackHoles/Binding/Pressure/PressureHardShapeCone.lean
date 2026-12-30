import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardQuotient

/-! The exact relation of fixed-energy shape mass to a Cartesian conical slab. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PressureHardShapeCone

open MovingHardQuotient
open private vacancyRestAtEnergy_measurable vacancyRestClose_smul vacancyRadialPower
  coareaEnergy_continuous vacancyRestDensity_measurable from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private radialShape orbitLength vacancyRestShape_radial from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private Patch.mass Patch.mass_lt_top from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

private theorem rayShape {n : ℕ} (q : Shell n) {d : ℝ} (hd : 0 < d) :
    shape (vacancyRestClose (d • q)) = shape (vacancyRestClose q) := by
  rw [vacancyRestShape_radial, vacancyRestShape_radial, vacancyRestClose_smul]
  have hLength (v : Shell (n + 1)) : orbitLength (d • v) = d * orbitLength v := by
    simp only [orbitLength, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hd.le, Finset.mul_sum]
  unfold radialShape
  rw [hLength]
  funext i
  rw [Pi.smul_apply, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]

private theorem fixedShape {n : ℕ} (c : Constants) (u : VacancyDirection n) {d : ℝ}
    (hd : 0 < d) :
    shape (vacancyRestAtEnergy c d u) = shape (vacancyRestAtEnergy c 1 u) := by
  unfold vacancyRestAtEnergy
  rw [show d / vacancyRestRate c u = d * (1 / vacancyRestRate c u) by ring, ← smul_smul]
  exact rayShape _ hd

private theorem restDensity_scale {n : ℕ} (c : Constants) (u : VacancyDirection n)
    {d : ℝ} (hd : 0 ≤ d) :
    vacancyRestDensity c d u = ENNReal.ofReal (d ^ vacancyRadialPower n) * vacancyRestDensity c 1 u := by
  unfold vacancyRestDensity
  rw [← ENNReal.ofReal_mul (pow_nonneg hd _)]
  congr 1
  simp only [div_eq_mul_inv, mul_pow, one_mul]
  ring

/-- Shape readings on every positive fixed-energy slice are scalar
multiples of the reference slice at energy one. -/
theorem restShape_scale (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 < d)
    {S : Set (Shell (n + 1))} (hS : MeasurableSet S) :
    vacancyRestFibre c d (shape ⁻¹' S) =
      ENNReal.ofReal (d ^ vacancyRadialPower n) * vacancyRestFibre c 1 (shape ⁻¹' S) := by
  have hS' := hS.preimage (vacancyShape_measurable (n + 1))
  unfold vacancyRestFibre
  rw [Measure.map_apply (vacancyRestAtEnergy_measurable c n d) hS',
    Measure.map_apply (vacancyRestAtEnergy_measurable c n 1) hS']
  have hE : vacancyRestAtEnergy c d ⁻¹' (shape ⁻¹' S) =
      vacancyRestAtEnergy c 1 ⁻¹' (shape ⁻¹' S) := by
    ext u
    change shape (vacancyRestAtEnergy c d u) ∈ S ↔ shape (vacancyRestAtEnergy c 1 u) ∈ S
    rw [fixedShape c u hd]
  rw [hE, withDensity_apply _ (hS'.preimage (vacancyRestAtEnergy_measurable c n 1)),
    withDensity_apply _ (hS'.preimage (vacancyRestAtEnergy_measurable c n 1))]
  simp_rw [restDensity_scale c _ hd.le]
  exact lintegral_const_mul _ ((vacancyRestDensity_measurable c n).comp (measurable_const.prodMk measurable_id))

/-- Integrating the Cartesian free-leg volume over a fixed positive
energy slab gives the exact reference angular mass times the radial
integral. This identity applies to every measurable shape subset of the
physical hard patch. -/
theorem reference_conical_slab (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (hsub : S ⊆ MovingHardGeometry.patch (m + 2))
    {a b : ℝ} (ha : 0 < a) :
    volume {q : Shell (m + 1) |
        BH.Body.energy c (vacancyRestClose q) ∈ Icc a b ∧ shape (vacancyRestClose q) ∈ S} =
      ((∫⁻ d in Icc a b, ENNReal.ofReal (d ^ vacancyRadialPower (m + 1))) *
        Patch.mass (MovingHardGeometry.densityPatch c (n := m + 1) hn)) * reference c hn S := by
  let n := m + 1
  let I := Icc a b
  let T : Set (Shell (n + 1)) := shape ⁻¹' S
  let Z := I ×ˢ T
  have hT : MeasurableSet T := hS.preimage (vacancyShape_measurable (n + 1))
  have hI : MeasurableSet I := measurableSet_Icc
  have hZ : MeasurableSet Z := hI.prod hT
  let φ (q : Shell n) :=
    (BH.Body.energy c (vacancyRestClose q), vacancyRestClose q)
  have hφ : Measurable φ := ((coareaEnergy_continuous c _).measurable.comp
    (vacancyRestClose_continuous n).measurable).prodMk (vacancyRestClose_continuous n).measurable
  have hOne : (fun q => Z.indicator (1 : ℝ × Shell (n + 1) → ℝ≥0∞) (φ q)) =
      (φ ⁻¹' Z).indicator 1 := rfl
  change volume (φ ⁻¹' Z) = _
  rw [← lintegral_indicator_one (hZ.preimage hφ), ← hOne]
  dsimp only [φ]
  rw [lintegral_vacancyRestCoarea c (F := Z.indicator (1 : ℝ × Shell (n + 1) → ℝ≥0∞))
    (measurable_const.indicator hZ)]
  have hInner (d : ℝ) :
      (∫⁻ k, Z.indicator (1 : ℝ × Shell (n + 1) → ℝ≥0∞) (d, k) ∂vacancyRestFibre c d) =
      I.indicator (fun u => ENNReal.ofReal (u ^ vacancyRadialPower n) *
        vacancyRestFibre c (n := n) 1 T) d := by
    by_cases hd : d ∈ I
    · have hEq : (fun k => Z.indicator (1 : ℝ × Shell (n + 1) → ℝ≥0∞) (d, k)) =
          T.indicator 1 := by
        funext k
        by_cases hk : k ∈ T <;> simp [Z, hd, hk]
      rw [hEq, lintegral_indicator_one hT, Set.indicator_of_mem hd]
      exact restShape_scale c (ha.trans_le hd.1) hS
    · have hEq : (fun k => Z.indicator (1 : ℝ × Shell (n + 1) → ℝ≥0∞) (d, k)) = 0 := by
        funext k
        simp [Z, hd]
      simp only [hEq, Pi.zero_def, lintegral_zero, Set.indicator_of_notMem hd]
  simp_rw [hInner]
  rw [lintegral_indicator hI, Measure.restrict_restrict hI,
    inter_eq_left.mpr (show I ⊆ Ioi 0 from fun d hd => ha.trans_le hd.1)]
  have hPow : Measurable (fun d : ℝ => ENNReal.ofReal (d ^ vacancyRadialPower n)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_mul_const _ hPow]
  rw [reference_apply_of_subset c hn hS hsub]
  let P := MovingHardGeometry.densityPatch c (n := n) hn
  have hNonzero : Patch.mass P ≠ 0 := P.mass_pos.ne'
  have hFinite : Patch.mass P ≠ ⊤ := (Patch.mass_lt_top P).ne
  change _ = _ * Patch.mass P * ((Patch.mass P)⁻¹ * vacancyRestFibre c 1 T)
  rw [mul_assoc, ← mul_assoc (Patch.mass P), ENNReal.mul_inv_cancel hNonzero hFinite, one_mul]

end QG.Scalar.Binding.PressureHardShapeCone
