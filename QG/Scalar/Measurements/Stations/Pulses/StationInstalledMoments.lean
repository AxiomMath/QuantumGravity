import QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes

/-! Transfer the comoving half-energy error to the instantaneous physical
energy of the installed real axes. -/

noncomputable section
open QG.ScalarModel QG.Boson QG.Canonical.StationSources
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private prefixNorm_add from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb

set_option autoImplicit false
set_option maxHeartbeats 700000

private def stationEnergyMap (c : Constants) (L : ℝ) : Amp →ₗ[ℝ] Amp where
  toFun f := toEnergy c (dilate L⁻¹ f)
  map_add' f g := by
    funext k i
    simp only [toEnergy, weightedAmp, dilate, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_add]
  map_smul' a f := by
    funext k i
    simp only [toEnergy, weightedAmp, dilate, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    ring

/-- The comoving weight and physical energy weight differ after undoing
the dilation by the single constant √(ℏ/b). -/
theorem stationAxisError_energy (c : Constants) {b L ε : ℝ}
    (hb : 0 < b) (hL : 0 < L) {actual ideal : Amp} (h : axisError b L ε actual ideal) :
    let q := fun f => toEnergy c (dilate L⁻¹ f)
    Amplitude (q actual - q ideal) ∧
      normAmp (q actual - q ideal) ≤ Real.sqrt (c.hbar/b)*ε := by
  let d := actual - ideal
  let f := weightedAmp d (fun p => Real.sqrt (b*L*‖p‖))
  have hf : Amplitude f := h.2.2.1
  have hInv := inv_pos.mpr hL
  have he : stationEnergyMap c L d = Real.sqrt (c.hbar/b) • dilate L⁻¹ f := by
    funext k i
    change Real.sqrt (c.hbar * ‖k‖) •
        (((L⁻¹) ^ (3/2 : ℝ) : ℝ) * d (L⁻¹ • k) i) =
      Real.sqrt (c.hbar / b) •
        (((L⁻¹) ^ (3/2 : ℝ) : ℝ) * (Real.sqrt (b*L*‖L⁻¹ • k‖) • d (L⁻¹ • k) i))
    have hw : b*L*(L⁻¹*‖k‖) = b*‖k‖ := by field_simp
    have hScale : (c.hbar/b)*(b*‖k‖) = c.hbar*‖k‖ := by field_simp
    rw [norm_smul, Real.norm_of_nonneg hInv.le, hw,
      ← hScale, Real.sqrt_mul (div_nonneg c.quantum.le hb.le)]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  change Amplitude (stationEnergyMap c L actual - stationEnergyMap c L ideal) ∧
    normAmp (stationEnergyMap c L actual - stationEnergyMap c L ideal) ≤ _
  rw [← map_sub, show actual - ideal = d from rfl, he]
  have hDilate := dilate_valid hInv hf
  refine ⟨QG.Scalar.Fields.line_valid hDilate _,?_⟩
  rw [normAmp_real_smul _ hDilate, abs_of_nonneg (Real.sqrt_nonneg _),
    show normAmp (dilate L⁻¹ f) = normAmp f by simp only [normAmp, dilate_pair hInv]]
  exact mul_le_mul_of_nonneg_left h.2.2.2 (Real.sqrt_nonneg _)

variable {ι : Type} [Fintype ι]

/-- The diagonal half-energy norm of each installed axis retains the
original square-root scale under the charged comoving error. -/
theorem stationCorrected_norm_bounds (c : Constants) {b L ε Z B : ℝ}
    (hb : 0 < b) (hL : 0 < L) (hZ : 1 ≤ Z) (hB : 1 ≤ B)
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hIdeal : ∀ i, let q := toEnergy c (dilate L⁻¹ (ideal i))
      Amplitude q ∧ Real.sqrt Z/B ≤ normAmp q ∧ normAmp q ≤ B*Real.sqrt Z)
    (hSmall : Real.sqrt (c.hbar/b)*ε ≤ 1/(2*B)) :
    ∀ i, let q := toEnergy c (dilate L⁻¹ (installed i))
      Amplitude q ∧ Real.sqrt Z/(2*B) ≤ normAmp q ∧ normAmp q ≤ 2*B*Real.sqrt Z := by
  intro i q
  let p := toEnergy c (dilate L⁻¹ (ideal i))
  have hs : (1:ℝ) ≤ Real.sqrt Z := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hZ
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hp,hpLower,hpUpper⟩ := hIdeal i
  obtain ⟨hd,hdBound⟩ := stationAxisError_energy c hb hL (h.2.1 i).2.2.2
  have hdSmall : normAmp (q-p) ≤ Real.sqrt Z/(2*B) :=
    hdBound.trans (hSmall.trans (div_le_div_of_nonneg_right hs (by positivity)))
  have hq : Amplitude q := by
    simpa only [sub_add_cancel] using amplitude_add hd hp
  have hTriangle : normAmp p ≤ normAmp q + normAmp (q-p) := by
    have hTri := prefixNorm_add hq (QG.Scalar.Fields.line_valid hd (-1))
    rw [show q + (-1:ℝ) • (q-p) = p by rw [neg_one_smul]; abel,
      normAmp_real_smul _ hd, abs_neg, abs_one, one_mul] at hTri
    exact hTri
  have hUpper : normAmp q ≤ normAmp (q-p) + normAmp p := by
    simpa only [sub_add_cancel] using prefixNorm_add hd hp
  have hHalf : Real.sqrt Z/(2*B) ≤ B*Real.sqrt Z := by
    calc
      _ ≤ Real.sqrt Z := div_le_self (Real.sqrt_nonneg _) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hB
  have hTwo : Real.sqrt Z/B = 2*(Real.sqrt Z/(2*B)) := by field_simp
  change Real.sqrt Z/B ≤ normAmp p at hpLower
  change normAmp p ≤ B*Real.sqrt Z at hpUpper
  exact ⟨hq,by linarith only [hpLower,hTriangle,hdSmall,hTwo],
    by linarith only [hUpper,hpUpper,hdSmall,hHalf]⟩

end QG.Scalar.Measurements.Stations
