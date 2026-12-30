import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFullEnergy

/-! The normalized Volume I bracket on the original momentum measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay QG.Spectral
open private spinMassDensity spinMassDensity_nonneg spinMassDensity_measurable sectorAnnularBudget
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTableLaboratoryPrice
open private gateValue_measurable from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier

/-- The bracket in Volume I `sp:I:qu:cal-comm`, evaluated on one original
momentum list and restricted to the active installed gate. -/
def responseCalibrationPrintedPrice (c : Constants) (W : Windows) (start cap : ℝ)
    (d : ℕ) {m : ℕ} (k : Shell m) : ℝ :=
  let r := (2 : ℝ)^d
  let j := W.stage r
  let x (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
  let A := ∑ e ∈ responseCalibrationRetainedRings j, calibrationAnnulusWeight e * x e^2
  let C := ∑ e ∈ responseCalibrationRetainedRings j, (2 : ℝ)^e * calibrationAnnulusWeight e * x e^2
  let H := ∑ e ∈ responseCalibrationAnchorRings, x e
  let Y := ∑ e ∈ responseCalibrationThirdRings j, Real.sqrt ((2 : ℝ)^e) * x e
  if gateValue c W start cap d k ≠ 0 then
    r * ((1+C/A) * H^2 * Y + Real.exp (-(j : ℝ))) else 0

private theorem printedPrice_nonneg (c : Constants) (W : Windows) (start cap : ℝ)
    (d : ℕ) {m : ℕ} (k : Shell m) : 0 ≤ responseCalibrationPrintedPrice c W start cap d k := by
  unfold responseCalibrationPrintedPrice
  dsimp only
  split
  · let j := W.stage ((2 : ℝ)^d)
    let x (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
    have hx (e : ℤ) := responseCalibration_annularAmplitude_nonnegative k ((2 : ℝ)^e) d
    have hw (e : ℤ) : 0 ≤ calibrationAnnulusWeight e := by unfold calibrationAnnulusWeight; positivity
    have ha : 0 ≤ ∑ e ∈ responseCalibrationRetainedRings j, calibrationAnnulusWeight e * x e^2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)
    have hc : 0 ≤ ∑ e ∈ responseCalibrationRetainedRings j, (2 : ℝ)^e * calibrationAnnulusWeight e * x e^2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (by positivity) (hw e)) (sq_nonneg _)
    have hy : 0 ≤ ∑ e ∈ responseCalibrationThirdRings j, Real.sqrt ((2 : ℝ)^e) * x e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (hx e)
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (mul_nonneg
      (add_nonneg zero_le_one (div_nonneg hc ha)) (sq_nonneg _)) hy) (Real.exp_nonneg _))
  · exact le_rfl

private theorem printedPrice_measurable (c : Constants) (W : Windows) (start cap : ℝ)
    (d m : ℕ) : Measurable (responseCalibrationPrintedPrice c W start cap d : Shell m → ℝ) := by
  let j := W.stage ((2 : ℝ)^d)
  let x (e : ℤ) (k : Shell m) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
  have hx (e : ℤ) : Measurable (x e) := by
    unfold x responseCalibrationAnnularAmplitude
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul
      ((relativeEntry_countBandNumber _ (responseCalibration_physicalAnnulus_measurable _ _)).measurable m))).div_const _
  have hA := Finset.measurable_sum (responseCalibrationRetainedRings j) fun e _ =>
    (measurable_const (a := calibrationAnnulusWeight e)).mul ((hx e).pow_const 2)
  have hC := Finset.measurable_sum (responseCalibrationRetainedRings j) fun e _ =>
    (measurable_const (a := (2 : ℝ)^e * calibrationAnnulusWeight e)).mul ((hx e).pow_const 2)
  have hH := Finset.measurable_sum responseCalibrationAnchorRings fun e _ => hx e
  have hY := Finset.measurable_sum (responseCalibrationThirdRings j) fun e _ =>
    (measurable_const (a := Real.sqrt ((2 : ℝ)^e))).mul (hx e)
  have hg := gateValue_measurable c W start cap d m
  unfold responseCalibrationPrintedPrice
  refine Measurable.ite (hg (measurableSet_singleton 0)).compl ?_ measurable_const
  exact measurable_const.mul ((((measurable_const.add (hC.div hA)).mul (hH.pow_const 2)).mul hY).add
    measurable_const)

private theorem printedPrice_le_energy (c : Constants) (W : Windows) (start cap : ℝ)
    (hcap : 0 ≤ cap) (d : ℕ) (hl : Late c W d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (k : Shell m),
      responseCalibrationPrintedPrice c W start cap d k ≤ C * (freeTotal c.hbar k).1 := by
  obtain ⟨C, hC, hPrice⟩ := responseCalibration_installed_mainErrorSum c W start cap hcap
    responseCalibrationAnchorRings (K := 2) (by norm_num)
  refine ⟨C, hC, fun m k => ?_⟩
  by_cases hg : gateValue c W start cap d k = 0
  · simp [responseCalibrationPrintedPrice, hg]
    rw [freeTotal_time]
    exact mul_nonneg hC (Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg _))
  let j := W.stage ((2 : ℝ)^d)
  let U := responseCalibrationThirdRings j
  have hR := responseCalibration_anchorRings_subset hl.stage
  have hU : U ⊆ responseCalibrationRetainedRings j := Finset.filter_subset _ _
  have hUpper (e : ℤ) (he : e ∈ U) : (2 : ℝ)^e ≤ 2 := by
    have h := (Finset.mem_filter.mp he).2.le
    simpa only [zpow_one] using (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr h
  have h := hPrice {d} (fun _ => U) m k
    (fun s hs => by obtain rfl := Finset.mem_singleton.mp hs; exact hl)
    (fun s hs => by obtain rfl := Finset.mem_singleton.mp hs; exact hg)
    (fun s hs => by obtain rfl := Finset.mem_singleton.mp hs; exact hR)
    (fun s hs => by obtain rfl := Finset.mem_singleton.mp hs; exact hU)
    (fun _ _ e he => hUpper e he)
  dsimp only at h
  rw [Finset.sum_singleton, Real.sq_sqrt (Finset.sum_nonneg fun e _ =>
    mul_nonneg (by unfold calibrationAnnulusWeight; positivity) (sq_nonneg _))] at h
  unfold responseCalibrationPrintedPrice
  dsimp only
  rw [ite_eq_left hg]
  exact h

private theorem laboratoryBudget_le_printed {c : Constants} (x : Realized c) (W : Windows)
    (start cap : ℝ) (hcap : 0 ≤ cap) (d : ℕ) (hl : Late c W d)
    (v : x.H.E) (hv : v ∈ x.F.energy.operator.domain) :
    let J := max 1 (2 * (c.hbar⁻¹)^2)
    let price (m : ℕ) := ∫ k : Shell m,
      responseCalibrationPrintedPrice c W start cap d k * spinMassDensity x v m k
    Summable price ∧
      (∑' m, sectorAnnularBudget x W start cap d v m) ≤ J * ∑' m, price m := by
  intro J price
  have hEnergy := operatorToRoot (freeOrbit x.F c.quantum).positive hv
  have hMoment := responseCalibration_firstMoment_of_rootGraph x
    (show Graph x.F.energy.root v (x.F.energy.root ⟨v,hEnergy⟩) from ⟨hEnergy,rfl⟩)
  obtain ⟨C, hC, hPay⟩ := printedPrice_le_energy c W start cap hcap d hl
  have hP (m : ℕ) (k : Shell m) : 0 ≤
      responseCalibrationPrintedPrice c W start cap d k * spinMassDensity x v m k :=
    mul_nonneg (printedPrice_nonneg c W start cap d k) (spinMassDensity_nonneg x v m k)
  have hI (m : ℕ) : Integrable (fun k =>
      responseCalibrationPrintedPrice c W start cap d k * spinMassDensity x v m k) volume :=
    ((hMoment.1 m).const_mul C).mono'
      (((printedPrice_measurable c W start cap d m).aemeasurable.mul
        (spinMassDensity_measurable x v m)).aestronglyMeasurable)
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (hP m k), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hPay m k) (spinMassDensity_nonneg x v m k))
  have hS : Summable price := by
    apply Summable.of_nonneg_of_le (fun m => integral_nonneg (hP m)) ?_ (hMoment.2.summable.mul_left C)
    intro m
    rw [← integral_const_mul]
    exact integral_mono (hI m) ((hMoment.1 m).const_mul C) (fun k => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hPay m k) (spinMassDensity_nonneg x v m k))
  have hDiag (m : ℕ) : sectorAnnularBudget x W start cap d v m ≤ J * price m := by
    unfold sectorAnnularBudget price
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun k => mul_nonneg
        (responseCalibration_installedAnnularPrice_nonnegative c W start cap _ _ d k)
        (spinMassDensity_nonneg x v m k)
    · exact (hI m).const_mul J
    · exact ae_of_all _ fun k => by
        dsimp only
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (responseCalibration_installedAnnularPrice_le_printed c W start cap _ _ d hl k)
          (spinMassDensity_nonneg x v m k)
  have hLab := Summable.of_nonneg_of_le (fun m => integral_nonneg fun k => mul_nonneg
    (responseCalibration_installedAnnularPrice_nonnegative c W start cap _ _ d k)
    (spinMassDensity_nonneg x v m k)) hDiag (hS.mul_left J)
  exact ⟨hS, (hLab.tsum_le_tsum hDiag (hS.mul_left J)).trans_eq tsum_mul_left⟩

/-- The diagonal Volume I commutator estimate on the physical free-energy
operator domain and the original Lebesgue sector measure. -/
theorem einsteinTable_commutator_fullEnergy_printed_le (c : Constants) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (j : ℕ) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i),
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (d : ℕ), r₀ ≤ (2 : ℝ)^d →
        ∀ (x : Realized c) (W : Windows) (start cap : ℝ), 0 ≤ cap →
        ∀ (_hl : Late c W d) (_hj : W.stage ((2 : ℝ)^d) = j)
          (v z : x.H.E), Graph x.F.energy.operator v z →
        let T := atScale x W start cap d (einsteinTable c L hL (W.stage ((2 : ℝ)^d)))
        let price (m : ℕ) := ∫ k : Shell m, responseCalibrationPrintedPrice c W start cap d k *
          ∑ σ : Spins m, ‖x.F.wave m v k σ‖^2
        Summable price ∧ ‖⟪z,T v⟫_ℂ - ⟪v,T z⟫_ℂ‖ ≤ K * ∑' m, price m := by
  obtain ⟨K, hK, hLab⟩ := einsteinTable_commutator_fullEnergy_laboratory_le c
  let J := max 1 (2 * (c.hbar⁻¹)^2)
  have hJ : 1 ≤ J := le_max_left _ _
  refine ⟨2*K*J, by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hJ)],
    fun j L hL => ?_⟩
  obtain ⟨r₀, hr₀, hUse⟩ := hLab j L hL
  refine ⟨r₀, hr₀, fun d hd x W start cap hcap hl hj v z hv => ?_⟩
  intro T price
  obtain ⟨hS, hb⟩ := laboratoryBudget_le_printed x W start cap hcap d hl v hv.choose
  refine ⟨hS, (hUse d hd x W start cap hcap hl hj v v z z hv hv).trans ?_⟩
  have hb' : (∑' m, sectorAnnularBudget x W start cap d v m) ≤ J * ∑' m, price m := hb
  exact (mul_le_mul_of_nonneg_left (add_le_add hb' hb') (zero_le_one.trans hK)).trans_eq (by ring)

end QG.Scalar.Scattering.ParticleCalibration
